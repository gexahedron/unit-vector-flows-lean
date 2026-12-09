# Selected-stage energy bound: exact-source referee

**PASS at independent mathematical and retained-witness contract source-review level for the clarified nonempty-stage action.** Reviewed all 105 lines of `JainFirst/Pairwise/NativeSelectedStageEnergyBound.lean`, SHA-256 `05cb617531b3b5a77e49f4b2175a4798c0e32913d481f19f41f3ebcfc16b18e0`. The two heads fully establish the required fixed-index physical-energy bounds at stages different from `∅`. This is not an all-stage native-index claim. Compilation, exported-origin/axiom checks and artifact acceptance are separate; this review alone gives no blueprint status credit. No compiler, Git operation or canonical-source edit was performed by this referee.

## Fixed-ended fibres and quantifier order

`nativeSelectedStage_fixedIndex_energy_bound` (54–71) accepts the same original `OrdinaryStageFamily`, its unchanged `δ` with `StageWeight`, a nonempty stage, the complete original ordered chords and an integer `k`. Its fibre condition is exactly the index of the actual derivative at zero of the retained `selectedSection` chart.

If the fibre is empty, the theorem chooses bound zero and eliminates any proposed strip in that fibre. If it is nonempty, it chooses an actual reference strip `v` of that exact same datum, stage, chord pair and index. For every other strip `u` in the fibre, `hu.trans hv.symm` identifies those actual retained derivative indices. The accepted `nativeSelectedStage_chart_fixedIndex_energy_eq` gives `u.energy = v.energy`; `max 0 v.energy` bounds the whole fibre and is nonnegative without any added energy assumption. There is no selection of another datum, Hamiltonian, J, height, end chord, section, frame or weight. This argument assumes neither strip finiteness nor compactness, regularity or an energy cutoff.

## Uniform bound over the finite original carriers

`nativeSelectedStage_fixedIndex_uniform_energy_bound` (76–103) has the order

`family, StageWeight family δ, k → ∃ B ≥ 0 → ∀ nonempty stage, full ordered chord pair, actual strip`.

Thus the bound is chosen before the stage, ends and strip. It may depend on the fixed integer `k`; the theorem does not assert one bound simultaneously for all integers.

The dependent sigma consists of a nonempty stage and a pair of its complete original chord carriers. The stage subtype is finite because `E` is finite, and every exact chord fibre is finite by `OrdinaryStage.chordFiniteness` for the supplied family. The construction uses no independently enumerated intersections or isolated/moduli carrier. Classical choice selects a bound for each such exact pair; its finite range is bounded above, and the final `max 0 M` is a nonnegative common bound. Both an empty total sigma and empty individual fixed-index strip fibres are covered. At application, the sigma element is literally the supplied stage, its supplied nonemptiness proof, and its original chords, so the retained section and derivative in `hBound` are the same ones in the theorem statement.

The energy-equality producer is the accepted `NativeSelectedStageFixedIndexEnergy.lean`, SHA-256 `27a36d5b2645945247c9d06511fa9c047c9d0478e0f2dd461366555d00577956`. Its actual chart-derivative comparison supplies the same-P/same-δ energy identity; the new bound introduces no additional numerical index witness.

## Base-stage and downstream advisory

The approved scope is explicitly the required retained-index fibres with `s ≠ ∅`, where the selected physical sections exist. The protected base count uses a separate local-packet/product-count route. This source does not prove a native base-stage fixed-index energy bound, product operator/index identification, base regularity or its continuation-end spectral gap.

Downstream statements phrased for **all** stages still require honest base-case bookkeeping and remain Open as applicable. They are not promoted by this source review. Neither compactness, quotient isolation, strip finiteness, ordered extraction nor any continuation energy bound follows from this energy-bound theorem alone.
