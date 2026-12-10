# Cross-check against the original coherent-corrections contract

The frozen source is `blueprint/atomic/catalogue.json` at `f733b04cb5f19babacbc90228efbb5179a9dc8e4`, Git blob `357a5864d369a981a88839c9e0b838ea2711d889`. The complete original predecessor node is preserved alongside this note in `original-coherent-corrections.json`.

The predecessor `continuation-maps--breaking-coherent-corrections` explicitly supplies one common threshold N and its chosen states for every R >= N. It places the closed ball of radius r in the tube's coordinate region and places each chosen state in that ball. This directly gives the regional-membership hypothesis used by the continuity consumer.

It also explicitly requires that, for every base neck a >= N, the points obtained by applying the original source gauge inverse to the original chosen state vary continuously in R near a. This is source-coordinate continuity. The original statement does not assume continuity of the final physical or native maps.

In the consumer, `Interfaces.lean` (Git blob `47cc6420dd0d90976a74d5c5539508cb0372ac9e`) defines `carriedState` using that same `sourceEquiv.symm`. Its `SourceCoordinatesContinuous` asks for continuity at each base on the gauge-domain preimage. `Families.lean` (Git blob `57ea20c8338e727b9d57b4c57fb416580ed5fa40`) quantifies the supplied N and keeps the original real neck value under `neckInclusion`. Its conclusion is on all of `Ici N`, including N. The consumer does not increase the threshold or select new states, gauges, frames, phase, weight or endpoints.

## Fit with the currently proposed predecessor implementation

This paragraph is a source-interface check of PR #193 at `ffd0d8cbefd46a9983df55c9f03e3f8ea9d3b5ea`; it is not a claim that the predecessor has compiled or been accepted.

Its `Main.lean` (blob `825d2e774c09ae5afb4e0fda0e82917001607b78`) selects the exact certified `continuousRetainedPaperFrames`, chooses its final common N before the breaking/base variables, and gives continuity of the literal inverse-source-equivalence-carried states with equality to the previously chosen states. The producer may choose that final N once; this consumer then retains it.

Its `PhaseContinuity.lean` (blob `2a0d583f1e3b0334eb0f7ecb2faafc736c8a12d4`) supplies an open physical-phase gauge neighborhood and its base point, defines `laterDomain` by intersecting that domain with N <= R, and proves openness in the later ray and the original-inclusion/base-point equality. Thus the local-domain transfer includes the initial endpoint in the relative topology. `OriginalContinuity.lean` (blob `224cedc828588f470159e0dc66cab76d7e46bfc3`) derives the source continuity from original equation and phase inputs without invoking this native-map continuity result.

That predecessor result is not already named `SourceCoordinatesContinuous`: the remaining attachment is the explicit domain/type transport at the supplied base point, using the same gauge and final N. It introduces no extra analytic premise. No peer source is changed here.

The original three prerequisite edges, Open status, and frozen blueprint layout remain unchanged. No manuscript change is indicated by this finite-neck continuity contract check.
