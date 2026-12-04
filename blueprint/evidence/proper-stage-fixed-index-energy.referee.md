# Retained proper-stage fixed-index energy: exact-source referee

**Verdict: PASS at mathematical and retained-witness contract source-review level for the four exact hashes below.** The main source supplies the full action `degree-energy-bound--proper-stage-fixed-index-energy`, rather than an implication about caller-supplied numerical index witnesses. This review does not certify compilation, axiom inventories, artifact provenance, or a blueprint status change. Those require separate accepted checks. No compiler, Git operation or canonical-source edit was performed by this referee.

| Implementation | Reviewed SHA-256 |
| --- | --- |
| `JainFirst/Native/StripAnalysis/StripInvertibleWeightNeighborhood.lean` | `f0bafec423d78e25d9959eda788b98475f38fbd4f37350565f99cccae628baca` |
| `JainFirst/Pairwise/NativeSelectedStageFixedIndexEnergyEuclidean.lean` | `bdc859e4da05914eecd3b4776441f316b48c0c5e648d4f0c8c02e108384a0ba5` |
| `JainFirst/Pairwise/NativeSelectedStageEnergyDegree.lean` | `45f0954a94d0217244e96bd0dae2181851c10b18cfbbb4cc10d6654148731aac` |
| `JainFirst/Pairwise/NativeSelectedStageFixedIndexEnergy.lean` | `27a36d5b2645945247c9d06511fa9c047c9d0478e0f2dd461366555d00577956` |

## Full retained-object contract

The main theorem quantifies every `OrdinaryStageFamily`, every original `δ` with `StageWeight`, every nonempty stage and every pair of actual strips with identical full ordered original chords. It uses precisely `selectedSection G φ family hw hs u` and its counterpart at `v`, their original frames, moving planes, weight-δ completed domains and full physical linearizations. It selects no replacement member, height, Hamiltonian, complex structure, strip, chart, frame or weight. The new Euclidean coordinate equivalences are used only to compare these same operators.

The first public main theorem derives the retained operators' index difference equal to the genuine signed determinant Maslov without any index-degree or energy premise. `selectedSection_fredholm` supplies each retained linearization's equality to its own round-model index and that same round model's Fredholmness. The comparison transfers back with the correct equality orientation. The final public wrapper rewrites the actual derivatives of the retained charts using their own `HasFDerivAt` witnesses. Thus its equal-index premise concerns the full unsliced native physical derivatives themselves; no arbitrary chart-index invariance or index-minus-one replacement is assumed.

The full stage with disjoint final supports is eliminated using the same `hw`'s empty chord carrier. Nonempty darts are derived from the supplied nonempty stage. The protected empty stage is excluded explicitly, as required by the action.

## Same-weight interval and end geometry

`StageWeight` alone does not store a bound below the old relative theorem's pre-datum cap. The new route avoids adding that missing premise: it proves the comparison directly for the retained sections at every supplied admissible `δ`.

The invertibility helper fixes one Banach domain at an arbitrary base weight, applies openness there to the bounded weight correction, and conjugates back by the actual weight gauges. Applying it at both endpoints of the same closed invertible interval gives a strictly larger open interval. The original `δ`, principal map and planes remain unchanged; the zero-bound case also works.

The Euclidean adapter chooses normalized `ψ/c` from the chord admissibility second conjunct. Its third conjunct supplies possibly different centered C¹ charts `χ`; `exists_exp_end_bound_changeChart` transfers those estimates into the same normalized `ψ`. The polarity is correct: `d=false` is output/atBot and uses `out=true`; `d=true` is input/atTop and uses `out=false`, hence `χ d (!d)`. One `ε>δ`, positive rate, normalized charts and end models are chosen before the arbitrary strip and arbitrary supplied transport. Both main comparison strips therefore share these end models. Constant straightened ends certify each retained transport itself; no new transport is chosen. The measured projector estimates, endpoint differential maps and constant-fibre conjugacies retain the original curved traces. No all-order selected-end-jet premise is used by this route.

## Original energy, class and sign

The pure bridge uses one paired lower/upper disc decomposition of the literal class `u.polygonClass - v.polygonClass`. The same two disc witnesses give both its determinant Maslov and original graph degrees. Identity-on-support lower/upper relabels and the verified vertex/stage formulas yield the positive integer identity `Maslov(u−v) = 2·sumDegree(u−v)`. The repaired explicit label unfolding changes no mathematical data or sign.

The physical energy theorem applies to the same member's datum after nondegeneracy is transferred through its literal height Hamiltonian. Its original formula is `energy(u)−energy(v) = 2π·sumDegree(u−v)`. The main source casts the retained integer index difference correctly and obtains `energy(u)−energy(v) = π·cast(index(Cᵤ)−index(Cᵥ))`. Equal actual retained indices therefore imply equal original physical energies, with the same order `u−v` throughout.
