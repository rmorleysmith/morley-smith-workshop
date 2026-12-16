# T<nnn>: <title>

Base branch: <branch>. Folder for new files: `tau-track/TauTrack/<Folder>/`. Existing files that may change: <none | list>.
Size estimate: <lines>. Written: <date>.

## Goal
<One paragraph: what will be true when this is done, and why it matters (which result it unblocks).>

## Target statements
<In mathematics, then a suggested Lean shape. Names and signatures are suggestions; the content is the spec.>

## Stages
1. <Each stage ends in theorems that are worth having even if the later stages are not reached.>
2. ...
Stretch: <what to attempt if the stages land.>

## What exists
<Files and declarations to read first, with what each gives. Known absences, with the grep that showed them.>

## Route
<A suggested route, marked as such; the implementer may find a better one.>

## Acceptance
- `lake build TauTrack.<Module>` under the cap, exit 0.
- `#print axioms` = `[propext, Classical.choice, Quot.sound]` for: <names>.
- <Scripts that must pass.>
