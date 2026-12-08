# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Statement review: continuation-maps--breaking-uniform-frames

Source: `research/agents/weight_actions/breakingframes/REFEREE-RECORD.md`

## Coordinator's record of the independent statement reviews (referees cbfref and cbfref2, 8 Dec 2026)

Action `continuation-maps--breaking-uniform-frames`. The referees are independent agents that did not write the
sources. Each delivered its report to the coordinator as a message; this record is written by the coordinator from
those reports. Compiled checks: `research/agents/continuation_breaking_frames/referee/` (first pass) and
`research/agents/continuation_breaking_frames/referee/pass2/RefCheck2.lean` (second pass; leanq check, exit 0, no
warnings).

### First pass (cbfref): NOT YET

Accepted: the final theorem covers all nine `PaperContinuation` constructors, every weight δ ≥ 0, every member,
both sides and every matched pair, with no hypothesis beyond the parameters of the problem; the frames are about
the literal preglues of the published preglue action in the same coordinates; the source and target spaces, the
weight centred at the original s = 0, K's ends and tracks, the brane tangents; the section is a restored section
(spatial section plus an offset, because the preglue is not a solution) and `physical_residual` is proved; the
centre value is not claimed small.

BLOCKING 1. "Background bounds fixed before R" was rendered by an abstract background in a compact set; nothing
said it was the true first jet of the preglue in the retained frame, and no field bounded the frame.

BLOCKING 2. The retained choice was an unspecified inhabitant chosen per neck length; the readout, the frame, its
form off the splice window, its R-uniform derivative bound and the core clause were lost for the retained family,
so most consumers could not be stated about it.

Coordinator's decision on continuity in the neck length: not part of this action (stage precedent); the consumer
`continuation-maps--breaking-equation-continuity` re-selects a neck-continuous member of the admissible types.

### Second pass (cbfref2), after the rework: YES after two additions

Both blocking findings of the first pass are resolved. `FixedCoefficients` now carries the fixed smooth readout,
the compact set of actual frame features with a frame-norm bound, injectivity of the readout's vertical
derivative, and the jet bound; `FramedSectionAt` carries the features, the readout identity of the tube, the
background as the true first jet, and the core clause (the statement of the published retained chart, proved, not
assumed). The retained families are members of strengthened admissible types (compact and moving class) whose
fields are the fixed transports, the spliced rotation fields, the alignments and the identities off the splice
window, the R-uniform bounds, the readout identities and the feature identity; `Nonempty` is proved from the actual
preglue frames, with no degenerate member. The types allow a later re-selection of a neck-continuous member. The
docstrings state: per-R choice, no continuity in R; δ is an index instantiated at the original retained weight; the
scope of the generic theorems. The mono lemmas carry the preglue clause.

Consumers (records on main): the preglue error, equation continuity (as a type), the nonlinear remainder, the
sliced inverse, value uniqueness, nearby coordinates and the native zero readback fit the strengthened types; the
boundary traces fit only with the fibrewise boundary clause below.

New findings of the second pass:

- F1, MUST-FIX. The transports were called certified but their tail certificates were not retained. Fix: fields
  `Tu_certified` / `Tw_certified` in the spliced and moving types.
- F2, BLOCKING (re-graded after a consumer's report). The forward boundary exactness of the tube at FIBRE points
  was used inside the construction and then dropped; "boundary-compatible spatial tubes" requires it, and the
  consumer `continuation-maps--breaking-boundary-traces` presupposes it. Fix: fields `lower_fibre` / `upper_fibre`
  in `FramedSectionAt`: every vector of the lower (upper) trace plane in the ball of the fixed radius is carried by
  the tube into K's lower (upper) track at that source position.
- Notes: in the generic coefficient record the frame feature is tied to the readout only at the class level; for
  the moving problem the retained frame is that of the planar-gauge pullback; continuity in R is not part of this
  action; consumers activate the local instances of `Interfaces.lean` as `Paper.lean` does.

Inputs used by the final proofs: the breaking preglue; the continuation sections; the chord ends of the central
levels; the end jets; the common weight; nondegeneracy of the stage chords (ordered levels); label transversality;
the native local zeros (smoothness of a state whose tube map is a native solution, for the core clause); a
transport-derivative lemma of the stage uniform frames; one identity of the selected weight. Not used: the base
stage of the mixed regularity and the all-strip Fredholm property. None of the added inputs descends from this
action.

Soundness (second pass): no sorry, axiom, native_decide, unsafe; every public declaration guarded; exhaustive
scan with pinned count; receipts for all modules match; no tracked file edited.

### Re-check of the additions (cbfref2): YES

Compiled check `research/agents/continuation_breaking_frames/referee/pass2/RefCheck3.lean` (leanq check, exit 0,
no warnings): the second-pass checks unchanged, plus the checks of the additions.

1. `lower_fibre` and `upper_fibre` are word for word the required fields, next to `full_sides`. They have content
   in both classes: the tangent clause at the core state 0 pins the trace planes to the brane tangents. Compact
   class: supplied from the exactness of the compact tube through the chain rule. Moving class: the base tube, then
   the planar gauge at t = 0 and the identity gauge at t = 1; the target is the same moving track as `full_sides`.
   `readout_injective_ball` is a true strengthening of `readout_injective` (which is kept) and is supplied from the
   existing uniform coefficient domain.
2. No new hypothesis anywhere up to the final theorems: the compiled statements of `paperAdmissibleFrames`,
   `paperBreakingFrames`, `retainedPaperFrames` and of the retained theorems are textually identical to the second
   pass.
3. F1 resolved: `Tu_certified` / `Tw_certified` are fields of all four types, about the retained transports of the
   same structure, copied by the mono lemmas; the older existence theorems keep their statements.
4. Nothing removed, renamed or reshaped: only eight modules and the two audit modules differ from the second pass;
   structures only gained fields; all projection names are unchanged.
5. Soundness: no sorry, axiom, native_decide, unsafe; 824 guards covering all 382 top-level public declarations and
   the fields; exhaustive scan pinned at 1965 constants; receipts for all 28 modules match; no tracked file edited.

Applications compiled by the referee: the retained fibre theorems on the retained family of an ordinary (compact)
problem and of the selected moving problem; all second-pass examples still compile. Only propext, Classical.choice
and Quot.sound occur.
