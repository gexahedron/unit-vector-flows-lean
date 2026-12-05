# Independent review: original chain classes, Maslov and concentration

Reviewer: `/root/base_gluing`. Date: 2026-12-05. Repository: `/workspace/scratch/7398a571d81c/unit-vector-flows-lean`.

## Verdict

Positive mathematical source review of `NativeSelectedStageChainClass`, `NativeSelectedStageChainMaslov`, `NativeSelectedStageChainEnergy`, `NativeSelectedStageChainConcentration` and `NativeSelectedStageChainProfiles`, all in `JainFirst/Pairwise/`. These modules retain the original graph, stage, full chord paths, labelled class, source density, selected profiles and stage weight. They derive a genuine closed geometric Maslov obstruction. They do not relabel an unproved Fredholm sum as a Maslov theorem.

The accompanying JSON records final frozen source SHA256 values and successful stable warning-as-error strict receipts for all five implementations and their expanded audit, with all five artifacts per module. Current source, direct-import and artifact hashes were checked against the receipts. The final audit source was independently reviewed: it checks all five actual module origins, including every private/generated constant, and 24 required public heads of the correct declaration kinds and owners. Its successful output inventories 76 declarations, including 41 private/generated declarations, and permits only `propext`, `Classical.choice` and `Quot.sound`. The 24 required public heads comprise 20 theorems and four definitions.

## Original closed class

The basic boundary identity uses the actual signed-square strip class and the complete chord paths, including their labelled side endpoints. For the code's orientation the boundary is the full input chain minus the full output chain. Finite telescoping matches the source output with the first output, each preceding input with the next output, and the final input with the source input. Thus the literal source class minus the sum of profile-strip classes is closed without assuming those classes are equal.

The auxiliary `PolygonClass.map_boundary_zero` proves naturality by the actual mapping-cone differential and opcycle pushforward. Its applications to the two native labels and to the family of graph-stage labels preserve the original closed class. `stageClosedDifference` is therefore the actual original difference embedded in the full labelled family, with a proof of closedness. It is not a class defined from an energy or index number.

Stationary members of the chain are allowed. The finite chain is nonempty by its `Fin (N+1)` indexing; its existence and nonemptiness are supplied by the actual selected-profile producer when the generic theorem is applied.

## Genuine determinant-Maslov calculation

`exists_discClasses_of_closed` applies the actual vanishing of ambient first homology to an arbitrary closed original two-label class. It produces ordinary relative classes on the original lower vertex support and upper stage support. This step uses no strip-class conservation premise and does not assume representation by a single relative disc.

The subsequent calculation evaluates the existing geometric determinant-Maslov homomorphism on those two genuine disc classes. The disc support signs and the `none`/`some stage` labels agree with the original pair. The graph-degree calibration therefore gives twice the original integral degree sum for this very closed class. This is a geometric Maslov integer, not a surrogate defined to make an energy equation true.

## Original physical energy difference

All strips are transported by the same actual time-dependent Hamiltonian flow into the final frame. The final-frame native area theorem evaluates the actual physical strip energy together with its original complete Hamiltonian endpoint integrals. These endpoint terms telescope because the complete adjacent chords are equal.

The character comparison also uses one actual endpoint gauge for the same transported branes. The gauge terms telescope along exactly the same ordered chord chain. The proof then compares the final-frame closed character with the original graph-degree character through the actual relabelling maps. Consequently the final result

`E(source) − Σ E(levels) = π · μ(original source-minus-chain class)`

comes from the original areas and boundary data. It does not assume total energy conservation, class conservation, regularity or a Fredholm-index sum. The remaining nondegeneracy premise is the actual original pair nondegeneracy needed for the established area theorem, and the concrete ordinary-family producer derives it from the supplied original `P`.

## Concentration inequality and the short-deficit corollary

`selectedProfiles_charge_le_closedMaslov` combines the newly constructed disjoint-window budget with the exact source-minus-chain energy formula. Its generic source-energy hypothesis is explicitly `E(w_n) ≤ E(source)` for sources with the same original full exterior chord pair. It does not insert a looser global cutoff into the deficit formula.

The charge is the integer sum of two per retained boundary atom and four per retained interior atom. `sum_cost_eq_pi_mul_charge` proves its normalization against the actual physical `cost`; positivity of π permits cancellation, and the resulting real inequality is transferred to integers. The charged points are precisely those in the supplied actual selected profiles.

The corollary assumes that this **closed geometric Maslov deficit** is less than two. If one retained point remained, the same cost is at least `2π`, contradicting the proved upper bound. Each same profile is then nonstationary by its existing essentiality clause. The theorem explicitly does not identify this hypothesis with a bound on the source's Fredholm index. That limitation is both mathematically necessary and accurately documented.

## Concrete same-family producer

`ordinaryStage_fixedIndex_profiles_with_closedMaslov_budget` calls the actual matched-profile producer once, retaining its `σ`, `c`, `p`, original `P`, original weight `hw`, and exact full matching chords. The energy budget returned by that producer is `E(u 0)`, not merely the common upper bound `B`. This sharp source energy was derived upstream from equality of the actual retained chart derivative indices of same-ended source strips.

The closed class `q` is then defined from `u 0` and those same profile strips. The theorem explicitly retains

`q.val = mixedStagePairClassMap G s ((u 0).polygonClass − Σ (p_i.strip).polygonClass)`.

The proof of that identity is reflexivity. It also retains the actual native ordered-profile predicate and full endpoint matching, so the resulting Maslov and charge inequalities belong to exactly the selected extraction. No second choice of profiles is made to obtain the geometric identity. Following the revised native extraction producer, this predicate is `NativeSelectedProfilesAlong`: strict common subsequence, centre order, no concentration off the same finite sets and exhaustion, together with the actual profile's value, gradient and compact-mass fields. The new producer does not separately claim the stronger all-chart-jet `OrderedLevelsAlong` upgrade. The generic concentration/chain theorems remain applicable to every supplied family from the existing full ordered-levels theorem.

The fixed-index producer is explicitly for `s ≠ ∅`, matching the retained `selectedSection` interface. The generic closed-class, energy and charge theorems do not impose that stage restriction, but this does not create an unproved fixed-index base-stage bridge.

## Manuscript correspondence and remaining gap

The source follows manuscript §3's “Compatible weights for strips,” “Closed classes and relative indices” and “Fixed-index energy bounds.” The explicit closed source-minus-chain class is the right object for applying the monotonicity identity `ω = πμ`. Whole chord matching supplies the correct cancellation for Hamiltonian end terms and the labelled boundary chains. I found no mathematical conflict requiring a manuscript change.

This package materially narrows the remaining native low-index compactness problem. It proves the exact geometric energy deficit and concentration cost of the same selected chain. It does not yet prove

`μ(source − chain) = ind(D_source) − Σ ind(D_level)`

for the original completed operators with different intermediate ends. Same-ended relative index formulas alone do not provide this cross-ended normalization. One must still attach the actual component Fredholm operators, endpoint normalizations and chain addition. Regularity can then be applied to those operators to rule out unwanted low-index configurations.

The result also does not construct an entire stable bubble tree, prove no-neck energy conservation, stabilize the full original labelled source class to a complete building, construct the compactified configuration topology or prove collars and boundary parity. Existing broad bubble-control and low-dimensional-compactification actions should therefore remain Open. The exact geometric class/energy/concentration substatements may be recorded as completed active prerequisites if they are needed by the chosen proof, without replacing the still-missing full operator action.
