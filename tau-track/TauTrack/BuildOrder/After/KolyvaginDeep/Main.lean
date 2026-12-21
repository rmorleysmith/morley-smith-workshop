/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

import TauTrack.KolyvaginDeep.Main

/-!
# Build order: after `TauTrack.KolyvaginDeep.Main`

This module declares nothing. A module that imports it is compiled after
`TauTrack.KolyvaginDeep.Main`
and sees none of its declarations, because the import above is not public. It keeps two
memory-heavy modules from being compiled at the same time. `scripts/build_lanes.py` writes these
files from `scripts/build_lanes.tsv`.
-/
