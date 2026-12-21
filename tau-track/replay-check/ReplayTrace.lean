/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.CoreM
import Lean.AddDecl
import Lean.Util.FoldConsts
import all LeanExport.Parse
/-!
# Replay of an export, one declaration at a time

A diagnostic for `leanchecker --from-export`, which replays a whole export in one call and so does
not say which declaration is slow. This program parses an export with `LeanExport.parseStream`
and sends the declarations to the kernel one at a time, in the order of `Lean/Replay.lean` of the
Lean distribution (by Kim Morrison), whose routine is copied here. It prints the wall time and resident memory of every declaration that
takes three seconds or more or raises the peak by 200 MB or more, and a line every 5000
declarations. It does not compare the postponed constructors and recursors, so it is not a
substitute for `leanchecker`.

Usage, from this directory:

    lean --run ReplayTrace.lean EXPORT [N] [path:SOURCE ...] [NAME ...]

* `N`: announce every declaration from the `N`-th on before it is checked, so that the last line
  printed names a declaration that does not finish.
* `NAME`: a theorem to add as an axiom with its type, not checked, so that the replay continues
  past it.
* `path:SOURCE`: print a shortest chain of uses from `SOURCE` to each `NAME`.
-/
open Lean

def rssMB : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/statm"
  match s.splitOn " " with
  | _ :: r :: _ => return r.toNat! * 4096 / 1048576
  | _ => return 0

structure Ctx where
  newConstants : Std.HashMap Name ConstantInfo
  assumed : NameSet := {}
  announceFrom : Nat := 1000000000

structure St where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}
  count : Nat := 0
  peak : Nat := 0

abbrev M := ReaderT Ctx <| StateRefT St IO

def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

def addDecl (name : Name) (d : Declaration) : M Unit := do
  let t0 ← IO.monoMsNow
  let m0 ← rssMB
  if (← get).count + 1 ≥ (← read).announceFrom then
    IO.println s!"BEGIN #{(← get).count + 1} {name}"
    (← IO.getStdout).flush
  match (← get).env.addDeclCore 0 0 d (cancelTk? := none) with
  | .ok env => modify fun s => { s with env := env }
  | .error ex => throw <| .userError s!"kernel rejected {name}: {← (ex.toMessageData {}).toString}"
  let t1 ← IO.monoMsNow
  let m1 ← rssMB
  modify fun s => { s with count := s.count + 1 }
  let s ← get
  if t1 - t0 ≥ 3000 || m1 ≥ s.peak + 200 then
    IO.println s!"SLOW #{s.count} {name}: {t1 - t0} ms, rss {m0} -> {m1} MB"
    (← IO.getStdout).flush
  if m1 > s.peak then modify fun s => { s with peak := m1 }
  if s.count % 5000 == 0 then
    IO.println s!"progress {s.count} rss {m1} MB t {t1 / 1000} s"
    (← IO.getStdout).flush

mutual
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    if (← get).pending.contains name then
      match ci with
      | .defnInfo   info => addDecl name (Declaration.defnDecl info)
      | .thmInfo    info =>
        if let some (.thmInfo info') := (← get).env.find? ci.name then
          if info.name == info'.name && info.type == info'.type &&
            info.levelParams == info'.levelParams && info.all == info'.all then
            return
        if (← read).assumed.contains name then
          IO.println s!"ASSUMED {name} (added as an axiom, not checked)"
          addDecl name (Declaration.axiomDecl { name := info.name, levelParams := info.levelParams, type := info.type, isUnsafe := false })
        else
          addDecl name (Declaration.thmDecl info)
      | .axiomInfo  info => addDecl name (Declaration.axiomDecl info)
      | .opaqueInfo info => addDecl name (Declaration.opaqueDecl info)
      | .inductInfo info =>
        let lparams := info.levelParams
        let nparams := info.numParams
        let all ← info.all.mapM fun n => do pure <| ((← read).newConstants[n]!)
        for o in all do
          modify fun s =>
            { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
        let ctorInfo ← all.mapM fun ci => do
          pure (ci, ← ci.inductiveVal!.ctors.mapM fun n => do pure ((← read).newConstants[n]!))
        for (ci, ctors) in ctorInfo do
          replayConstants ci.getUsedConstantsAsSet
          for ctor in ctors do
            replayConstants ctor.getUsedConstantsAsSet
        let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
          { name := ci.name, type := ci.type
            ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
        addDecl name (Declaration.inductDecl lparams nparams types false)
      | .ctorInfo info =>
        modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
      | .recInfo info =>
        modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
      | .quotInfo _ =>
        replayConstant `Eq
        addDecl name (Declaration.quotDecl)
      modify fun s => { s with pending := s.pending.erase name }

partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n
end

/-- Shortest chain of "uses" from `src` to `tgt`. -/
def findPath (cm : Std.HashMap Name ConstantInfo) (src tgt : Name) : Option (List Name) := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  let mut queue : Array Name := #[src]
  let mut seen : NameSet := NameSet.empty.insert src
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if n == tgt then break
    if let some ci := cm[n]? then
      let mut used := ci.getUsedConstantsAsSet.toList
      if let .inductInfo v := ci then
        used := used ++ v.ctors ++ v.all ++ [Lean.mkRecName n]
      for m in used do
        unless seen.contains m do
          seen := seen.insert m
          parent := parent.insert m n
          queue := queue.push m
  unless seen.contains tgt do return none
  let mut path := [tgt]
  let mut cur := tgt
  for _ in [0:100000] do
    if cur == src then break
    match parent[cur]? with
    | some p => path := p :: path; cur := p
    | none => break
  return some path

public def main (args : List String) : IO UInt32 := do
  let exportFile :: rest := args | throw <| IO.userError "usage: export [announceFrom] [assumed names...]"
  let announceFrom := (rest.head?.bind String.toNat?).getD 1000000000
  let pathSources := rest.filterMap fun a => if a.startsWith "path:" then some (a.drop 5).toString else none
  let assumedStrs := rest.filter fun a => a.toNat?.isNone && !a.startsWith "path:"
  IO.FS.withFile exportFile .read fun handle => do
    let t0 ← IO.monoMsNow
    let exportEnv ← LeanExport.parseStream (.ofHandle handle)
    let t1 ← IO.monoMsNow
    IO.println s!"parsed {exportEnv.constMap.size} constants in {(t1 - t0) / 1000} s, rss {← rssMB} MB"
    (← IO.getStdout).flush
    let mut assumed : NameSet := {}
    let mut sources : Array Name := #[]
    for (n, _) in exportEnv.constMap.toList do
      if assumedStrs.contains n.toString then assumed := assumed.insert n
      if pathSources.contains n.toString then sources := sources.push n
    IO.println s!"assumed: {assumed.toList}; path sources: {sources}"
    for src in sources do
      for tgt in assumed.toList do
        match findPath exportEnv.constMap src tgt with
        | some path =>
          IO.println s!"PATH {src} -> {tgt} ({path.length} steps):"
          for n in path do IO.println s!"    {n}"
        | none => IO.println s!"NO PATH {src} -> {tgt}"
    (← IO.getStdout).flush
    let env ← Lean.mkEmptyEnvironment
    let quotTargets := [`Quot.mk, `Quot.lift, `Quot.ind]
    let newConstants := quotTargets.foldl (init := exportEnv.constMap) (·.erase ·)
    let mut remaining : NameSet := ∅
    for (n, ci) in newConstants.toList do
      if !ci.isUnsafe && !ci.isPartial then remaining := remaining.insert n
    let (_, s) ← StateRefT'.run (s := ({ env := env.toKernelEnv, remaining } : St)) do
      ReaderT.run (r := ({ newConstants, assumed, announceFrom } : Ctx)) do
        replayConstant ``String.ofList
        replayConstant ``Char.ofNat
        for n in remaining do
          replayConstant n
    let t2 ← IO.monoMsNow
    IO.println s!"replayed {s.count} declarations in {(t2 - t1) / 1000} s, rss {← rssMB} MB, peak seen {s.peak} MB"
    IO.println s!"postponed: {s.postponedConstructors.size} constructors, {s.postponedRecursors.size} recursors (not compared by this diagnostic)"
    return 0
