# Independent source review: unbroken continuation topology

Reviewer: `/root/claims_review`, session `f62cf42020ac`.
Repository baseline: `717b24503cb7d36351ad7780c12c8680666de581`.
Claim: #222, `continuation-maps--unbroken-limit-convergence`.

## Decision and limits

The reviewed topological construction is mathematically faithful to the original action and its retained native objects. No source-level mathematical blocker was found in the six implementation files below.

This is an independent mathematical and original-contract review, not compiler or axiom-audit acceptance. The executor became unavailable before this review could run Lean. No build, fresh-root test, exhaustive originating-declaration audit, or current-head integration result is certified here. The original action also requires fixed-index preservation; the reviewed topology does not establish that part.

I did not author the six files in this review. I subsequently authored `NativeIndex.lean`; its separate author notes are not an independent review of that file.

## Source snapshots reviewed

All paths in this table are under `JainFirst/Unconditional/ContinuationUnbrokenConvergence/`.

| File | Source commit inspected | Git blob |
| --- | --- | --- |
| Generic.lean | `1f30561fe72ccf7e5816f126ae3d8cc9166a25c6` | `3293de81692d2c34da07f719fb0c06d1f3d4ba58` |
| Tails.lean | `1f30561fe72ccf7e5816f126ae3d8cc9166a25c6` | `0936122075cdee3d91b1c8aafb6ddb50b75dbfd3` |
| Main.lean | `1f30561fe72ccf7e5816f126ae3d8cc9166a25c6` | `b88c1c1379d8ceec260f2d238c7faa334610c416` |
| Compact.lean | `31beeb45184011c3a9ba4b385f91695d244f2d6e` | `4256a7bb46152be705440bea064aff26205940b4` |
| Cylindrical.lean | `31beeb45184011c3a9ba4b385f91695d244f2d6e` | `0081d82431be377267cd3a01af8d44c66693a37f` |
| Paper.lean | `31beeb45184011c3a9ba4b385f91695d244f2d6e` | `d60dcf0552c669ca75cf764e0affc3aac392ca34` |

Root announced a pending rename of an unused `hR` binder to `_hR` in Main's finite-window proof. That isolated binder rename would not change the mathematical statement or this review; other changes need their own review.

## Original action being consumed

The original action asks for every required continuation problem, a sequence of native strips of one fixed index, fixed full input and output chords, and an ordered extraction with the central level alone and no concentration point to converge uniformly on the compactified square to a native strip with those same full chords and index.

The original seven dependency arrows are:

1. `continuation-maps--ordered-levels`;
2. `continuation-maps--level-chord-matching`;
3. `continuation-maps--level-class-conservation`;
4. `continuation-maps--chain-index-identity`;
5. `continuation-maps--central-level-chord-ends`;
6. `continuation-analysis--native-local-zeros`;
7. `continuation-analysis--end-jets`.

The topology files consume the original ordered refinement, its residual-window clause, the supplied matched completed central level, and the empty central concentration set. They do not prove the extraction, matched chain, geometric class conservation, or original relative-index formula themselves. The retained bounded-energy hypothesis is the same one used by the supplied ordered extraction. No change to those dependency arrows is justified by this review.

## Uniform tails

The endpoint convention is preserved: the input lies at positive infinity and the output at negative infinity.

The generic endpoint-pinning lemmas apply connectedness to each original slice path in the metric space of complete transverse chords. A path contained in the union of separated chord neighbourhoods cannot move from one such neighbourhood to another. Its own asymptotic full chord therefore determines the chord on the entire ray.

The tail theorem obtains proximity to a finite set of complete endpoint chords from the already published escaping-window neck theorem. It instantiates that theorem with one literal centre at zero. The only new energy input is the original residual condition saying every compact window whose shift escapes that centre has mass tending to zero. The existing arbitrary escaping-limit theorem, compact target, autonomous endpoint completion, and finite full chord set are retained.

Each source strip's individual endpoint convergence is used only to identify which separated chord its far ray follows. No uniform endpoint convergence rate or tail constant for the source sequence is assumed. The common tail radius is obtained by the residual and neck argument. This is the substantive compactness gap filled by the construction.

The contradiction subsequences internal to the established escaping-window result do not change the output subsequence of the unbroken theorem.

## Whole compactified square

The compactification lemma combines:

- uniform convergence on each finite longitudinal window, including the closed transverse interval;
- the newly established uniform control of both infinite source tails;
- continuity of the limit on the compactified square, which supplies its own uniform end limits;
- equality of both entire compactified end paths.

Its elementary three-region estimate covers the negative tail, finite core, and positive tail. The two end edges are handled by exact path equality. Both transverse boundary sides remain included. The conclusion is convergence in the actual `C(ChordInterval × ChordInterval, M)` topology.

The central continuation map is never translated, reparametrized, or replaced by an autonomous representative.

## Matched central-only specialization

Main uses `N = 0` and subsingleton elimination on `Fin 1` to identify both outer matched chords with the original input and output. `sameEndStrip` changes only the endpoint type along those proven equalities; its continuous map, equation, side conditions, smoothness and finite-energy witness are the original central strip's.

The original central agreement is read on all of `closedStrip`, because the concentration set is empty. The locally uniform central convergence is then restricted to each compact finite rectangle. The original residual clause is specialized through `S.literal_zero`, not through a chosen translated centre.

The final output retains the exact `S.subsequence` and a map literally equal to `C.central.strip.map`.

## All required paper families

The compact adapter discharges escaping-limit production and exact endpoint rays using the same actual compact family. It uses actual compact removal branes, autonomous endpoint completeness and finite complete chord sets.

The cylindrical adapter retains the exact selected datum, buffered window, actual moving lower track, fixed upper brane, compact confinement region, full ordered chords, direction, family member and proper-stage condition. The original selected escaping-limit, exact-ray and finite-chord theorems discharge those inputs.

The paper theorem covers all nine stored constructors:

- ordinary;
- compact physical;
- compact final;
- ordinary to incoming;
- incoming to ordinary;
- selected compact;
- ordinary to selected incoming;
- selected incoming to ordinary;
- selected moving.

It quantifies over every member of each stored family. The selected moving case retains both directions through the constructor's direction parameter. The theorem does not add a caller-supplied uniform-tail bound or arbitrary escaping-limit hypothesis at paper level.

## Index boundary and manuscript fidelity

The topology does not identify indices of independently chosen retained charts. The main native regularity predicate retains an actual chart and represented state; neither surjectivity nor a native zero-set homeomorphism identifies its derivative's index with an independently selected derivative.

For a fixed pair, the existing native neighbourhood theorem makes the original polygon class eventually constant under the full-map convergence just proved. For the moving case, the original relative-index formula is attached to the literal collared/capped closed difference. Main's `retainedK_coefficientClass` neighbourhood theorem concerns a coefficient view and must not silently replace that literal collared class.

The original class-conservation prerequisite allows a further strict refinement. A late class equality on that refinement is enough for the index comparison; the already proved topological convergence on the original `S.subsequence` must stay unchanged.

The manuscript's continuation compactness argument is consistent with this route. I found no mathematical statement in the inspected continuation passages of `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` that this construction requires changing. It fills an unbroken compactness step; it does not by itself prove a global compactification, rule out bubbles, construct chain maps, or make the conjecture unconditional.

The absence of a completed original index attachment in the current formal API is a remaining formalization gap, not evidence that the paper's stated theorem is false.

## Acceptance still required

Before any claim that the entire original action is proved, the combined current source needs successful fresh implementation builds and exhaustive axiom audits, an independent review of the authored NativeIndex consumer, and an honest joint contract binding its relative law and Maslov character to the original required native compact and moving witnesses. A topological all-nine-constructor theorem plus an uninstantiated index consumer does not establish the entire action.
