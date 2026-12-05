# Independent review: selected-stage matching and concentration budgets

Reviewer: `/root/base_gluing`. Date: 2026-12-05. Repository: `/workspace/scratch/7398a571d81c/unit-vector-flows-lean`.

## Verdict and verification boundary

**Positive mathematical source review.** The eight implementation modules construct the actual missing principal-chain matching and physical concentration-budget inputs. I found no replacement of the original datum, weight, strips, chord paths, source density, selected profiles or concentration sets, and no circular assumption of class conservation, energy conservation, bubble exclusion, a Fredholm chain formula or the desired mass budget.

This review covers `NativeSelectedStageProfileMatching`, `NativeSelectedStageProfileNonempty`, `NativeSelectedStageMatchedProfiles`, `NativeSelectedStageConcentration`, `NativeSelectedStageConcentrationInterior`, `NativeSelectedStageConcentrationFinite`, `NativeSelectedStageConcentrationBudget` and `NativeSelectedStageConcentrationProfiles`, plus the source of `NativeSelectedStageProfileBudgetAudit`. All are under `JainFirst/Pairwise/`.

The companion JSON binds this review to the final frozen source SHA256 values and records successful stable warning-as-error strict receipts for all eight implementations and their audit, with all five artifacts per module. The final source differences, including the direct native-extraction producer and the exact original ordered-profile adapter, were independently read and reviewed. Current source, direct-import and artifact hashes were checked against the receipts. The final exhaustive audit covers 118 actual-origin declarations, including 74 private/generated declarations, and 31 explicitly required public theorem heads; only the three standard axioms occur.

The direct native-extraction producer deliberately retains local value/gradient/mass convergence and no concentration off the finite sets, without separately upgrading to all chart jets. This scope distinction is discussed below. The exact adapter applies to every already supplied full ordered-level selection and retains its stronger convergence guarantees.

## 1. What the matching construction proves

`ordinaryStage_selected_profile_endpoints` accepts the already supplied actual selected profiles, their ordered escaping centres and the extraction's exhaustive local-window mass estimate. It obtains moving cuts from those same profiles. It does not choose a different limit strip or re-extract a more convenient family.

The left and right exterior intervals are treated as genuine physical necks, using actual finite exterior cuts of the original source sequence. Monotonicity of the selected centres turns the common remainder estimate into uniform smallness on both exterior intervals. The intermediate intervals use the corresponding selected-cut local-mass theorem. The actual neck theorem is then applied on the literal vertex and stage branes, with nondegeneracy and chord finiteness derived from the same `OrdinaryStageFamily P`.

The resulting equalities are full Hamiltonian-chord equalities, not merely equality of values at one endpoint: the underlying neck theorem converts equality of initial points through `chord_initial_injective`. The order is correct for this code's convention: the source output equals the first profile output, each profile input equals the next profile output, and the final profile input equals the source input. This agrees with concatenation in the existing original strip model.

The further subsequence used to produce convenient cuts appears only inside a proof of chord equality. The exported profile objects and centre family remain the original supplied objects. Concentration inside the principal bodies is allowed. Consequently this theorem proves matching without silently requiring a bubble-free sequence.

The final exact adapter `ordinaryStage_ordered_profiles_matching_and_budget` makes the application to the existing full ordered-level theorem explicit: it accepts an arbitrary supplied nonempty profile family and its `OrderedLevelsAlong` witness, and proves matching and the sharp budget on those identical `p`, `σ` and `c`. There is no existential reselection and no imported proof of the desired conclusions. The supplied full all-chart-jet convergence remains available unchanged to every downstream consumer.

## 2. Why the selected family is nonempty

`ordinaryStage_small_windows_eventually_stationary` applies the actual no-profile theorem. Its imported proof constructs finite exterior cuts, proves the full source energy tends to zero from the two discarded tails and central neck, and then uses the actual analytic nonstationary energy gap to prove eventual stationarity of the entire compactified maps. No independent energy-gap hypothesis is supplied in the new application.

`ordinaryStage_exhaustive_centres_nonempty` uses that theorem when the proposed index set is `Fin 0`. Exhaustiveness then means small local mass everywhere. The conclusion contradicts the given nonstationarity of every source strip. For a successor index set, nonemptiness is direct.

`ordinaryStage_nonstationary_matched_profiles` directly calls the actual native selected-profile extraction underlying `memberOrderedLevels`. It chooses a positive minimum of its finitely many stage costs before the stage, full chord pair and source sequence. `lowerNativeProfileCost` only weakens the numerical window/concentration cost proofs to this minimum: its record update preserves the filled strip, full ends, concentration set, value convergence, gradient bound and compact-source mass fields literally. The chosen native extraction witnesses `σ`, `c` and these same physical profiles are then retained; the case split on the old number of levels merely exposes its positive successor form.

The new producer's predicate is `NativeSelectedProfilesAlong`, recording the strict common subsequence, centre order, no concentration off the same finite sets and exhaustion. Together with the actual profile fields, this proves a genuine native ordered extraction. It is not the stronger `OrderedLevelsAlong` predicate with its separate all-chart-jet principal-limit clause. The source documents that distinction. The existing full `OrderedLevelsAlong` theorem is unchanged, and the generic matching theorem reviewed above applies to every supplied family from it without replacing the profiles. Thus the new source does not establish a fresh all-jet upgrade, nor should it be used to weaken the existing ordered-levels action.

The finite selected chain is nonempty. The theorem does **not** assert that every filled principal strip is nonstationary when its concentration set is nonempty. The separate theorem deriving nonstationarity from an empty concentration set uses precisely the profile's existing essentiality disjunction.

## 3. Actual concentration costs

`Concentrates u z` means that one positive amount of original physical density is eventually present in every fixed ball about `z`. This property passes to every cofinal source subsequence. `selectedProfile_concentration` obtains it from the actual profile field by the literal longitudinal-shift mass identity. It neither changes the density nor replaces the selected set by another exceptional set.

At a boundary point, `exists_physicalFirstBubble_of_concentration` constructs an actual `PhysicalFirstBubbleWitness` using the fixed product-sphere inclusion and the literal lower or upper brane. Its component belongs to the structure frozen at the corresponding original boundary time. The witness retains the physical source subsequence, centres, scales, jets and full-area source footprint.

The lower area estimate uses the actual tame frozen structure. A nonconstant sphere costs at least `4π`; a disc on the actual vertex or stage brane costs at least `2π`. Thus every boundary concentration costs at least the universal disc threshold `2π`. This is a lower threshold, not a claim that the actual bubble has area exactly `2π` or that every individual stage has minimal disc area exactly `2π`.

The new footprint argument is a real geometric attachment: the triangle inequality, convergence of physical centres and the witness's shrinking condition put its retained expanding-rescaled footprint inside every fixed ball about the attaching point. `full_mass` then compares the same component's entire area with an eventual local bound on original source mass. A bad-subsequence contradiction proves eventual local mass greater than every `C < 2π`.

At an interior point, the code explicitly constructs blow-up centres and normalized scales after straightening the Hamiltonian equation. Since the attaching point lies strictly between the two boundary lines and scales tend to zero positively, both normalized boundary distances tend to infinity. The resulting plane compactifies to a genuine nonconstant sphere. Hamiltonian bubble transport restores the original frozen structure and preserves its area. An eventual local source bound therefore pays at least `4π`, even without assuming a global energy bound in this intermediate theorem.

The unified `cost z` is `4π` in the open strip and `2π` on its boundary. Its main application explicitly assumes `z ∈ complexStrip`, so the definition's behavior at points outside the strip creates no geometric overclaim. The eventual estimates assert a liminf lower bound: they do not assert eventual attainment of the threshold.

## 4. No double-counting of original source mass

There are two substantive disjointness steps.

First, `concentration_compact_mass_add_sum_cost_le_local_bound` starts with a compact source set `K` disjoint from a finite concentration set `Z`. It constructs one positive radius whose closed balls lie in `U ∩ Kᶜ` and are mutually separated. The finite family indexed by `Option Z` consists of `K` and the balls intersected with the actual strip. The proof checks measurability, pairwise disjointness and inclusion in `U`, then applies the nonnegative original-density sum bound. The limit of the core integral and every local charge therefore consume the same source budget. The small loss `δ` in each charge is removed only after summing finitely many terms.

Second, `selectedProfile_eventually_lt_windowMass` exhausts the full filled strip energy using the original compact profile cores, with expanding outer radius and shrinking holes at the same finite concentration set. The compact-core density convergence is exactly the retained `p.compact_mass`. A fixed source window containing both the chosen core and all concentration points must eventually carry every amount strictly below the full profile energy plus all its charges. A contradiction subsequence is used solely to prove this statement about the original selected sequence.

For finitely many profiles, escaping centre separation makes those finitely many fixed translated source windows pairwise disjoint eventually. Their densities are summed at one common source index after intersecting all eventual estimates. The result is

`Σᵢ (E(pᵢ.strip) + Σ_{z ∈ pᵢ.concentration} cost(z)) ≤ A`.

This is stronger than charging only the selected-profile quantum, and it is not obtained by summing separately proved inequalities with the same bound. The construction provides the needed disjoint regions before applying a single global source integral bound. `sum_cost_eq` correctly writes the charge as `2π` times the number of boundary atoms plus `4π` times the number of interior atoms on the selected sets.

## 5. Original witnesses, fixed index and the base stage

`ordinaryStage_matched_profiles_with_budget` calls the already proved matched native extraction once and applies the budget theorem to exactly its `σ`, `c` and `p`. The returned profiles satisfy `NativeSelectedProfilesAlong`, all the actual profile fields, and the sharpened physical budget. The matching proof and the mass proof are not combined using unrelated existential witnesses. The producer does not additionally claim all-chart-jet convergence. Independently, the generic budget and matching theorems apply to any supplied original full `OrderedLevelsAlong` selection and retain all its existing guarantees.

The bounded-energy matching and concentration constructions cover **every** stage, including `∅`. They use the actual stage nondegeneracy and full chord finiteness supplied by `P`; the base application is not replaced by a proper-stage approximation.

The fixed-index consumers remain explicitly restricted to `s ≠ ∅`, matching the domain of the retained `selectedSection`. Their weight is the supplied original `hw : StageWeight G φ P δ`. The actual derivative indices at zero are the ones in the theorem statement, with the same exponent instance as the established energy theorem.

The sharp fixed-index conclusion really uses `E(u 0)`: `nativeSelectedStage_chart_fixedIndex_energy_eq` gives `E(u n) = E(u 0)` for every source index, since all sources have the same ordered ends and the same retained derivative index. The extraction is then called with this exact energy as its bound. The separately chosen common bound `B` is used only to prove `E(u 0) ≤ B` and the uniform profile-count bound. There is no illicit replacement of a sequence's energy by a looser uniform cutoff in the sharp inequality.

The result does not transfer the proper-stage retained Fredholm-index expression to the distinct newly constructed base chart. Such a bridge would require its own actual operator comparison.

## 6. Correspondence with manuscript §3

I compared the statements with `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, §3, particularly “Compatible weights for strips,” “Closed classes and relative indices,” “Fixed-index energy bounds,” and “Minimal discs and point constraints.” The paper fixes factor-sphere area `4π`, closed labelled monotonicity constant `π`, and nonconstant disc/sphere thresholds `2π`/`4π`. The new concentration estimates use precisely those physical normalizations.

The chain matching retains whole parametrized asymptotic chord paths, as required by the paper's labelled cone classes. The fixed-index source-energy equality is the exact original fixed-ended relation from the paper, used through the already checked native derivative theorem. The newly proved mass budget is a legitimate compactness input to the paper's low-index exclusion arguments.

I found no contradiction requiring a manuscript correction in these modules. The paper invokes established Floer compactness and index restrictions at a broader level than the current native formalization. The new results should be described as closing the native matching and physical-budget inputs, not as completing those broader invocations.

## 7. Exact remaining scope

The new package does not prove:

- a new all-chart-jet principal-convergence upgrade in its direct producer (the existing full ordered-levels theorem is preserved separately);
- equality between total source energy and the sum of all principal and bubble energies;
- a no-neck energy identity, or stabilization of the original integral labelled source class;
- a complete extracted bubble tree, all its nodes and attachment maps, or the area of every component;
- additivity of the original Fredholm indices over differently ended principal strips and bubble components;
- nonstationarity of a principal strip carrying concentration;
- generic low-index bubble exclusion from the newly assembled chain without that operator/index comparison;
- the compactified zero/one-dimensional moduli space, its topology, coherent collars, coverage or boundary parity;
- a native finite count of the whole isolated fibre.

In particular, `ordinary-index-two-bubble-control` and `ordinary-low-dimensional-compactification` should remain Open. The existing one-principal index-loss theorem does not automatically apply to several differently ended principal strips, and the closed geometric Maslov calibration from the sibling chain package is not itself the missing Fredholm chain formula. The class and energy-conservation nodes also remain Open for the general required concentration configurations.

The source of the exhaustive audit is appropriate: it inventories all constants by actual originating module, including private and generated declarations via `import all`, checks thirty-one explicitly required public theorem heads and their owners, and recursively permits only `propext`, `Classical.choice` and `Quot.sound`. The extra required theorem is the exact original ordered-profile adapter. The final audit passed strictly on the frozen sources; its exact receipt and source hash are recorded in the companion snapshot.

## 8. Suggested status treatment for the base/all-stage gluing package

These are recommendations only; no blueprint file was edited by this reviewer.

1. **`strip-gluing--stage-class-addition`: Open → Conditional.** The previous substantive omission was the base-stage class attachment. `NativeBaseStagePreglueClass` now proves it for every sufficiently long-neck regional state of the original preglue, and hence for every actual retained regional zero at all stages. The fixed full-endpoint homotopy is constructed, not assumed. Nevertheless, the unchanged selected-correction-family application depends on the still-unconstructed base zeros and the full common-family selection. Conditional matches the existing supplied-zero policy of smooth recovery, finite energy and the physical equation.
2. **`gluing-convergence--proper-stage-total-energy`: retain Conditional.** The exact original energy-addition property now holds also at `∅`, for the same retained regional zeros. It yields convergence along any cofinal such family. The remaining condition belongs to construction of that actual family, not to an unresolved base energy identity. Do not claim energy-measure convergence or all derivative convergence from this scalar identity.
3. **`strip-gluing--stage-completed-correction`: retain Open.** Remove the obsolete evidence/assumption saying that base error transfer is missing: `restoredErrorForEvery_allStage` provides it on every original restored presentation with the original weight. Keep the actual missing uniform base retained-operator right inverse, its comparison with the native product chart, and the complete finite-carrier/common-constant assembly visible. Newly proved base regularity in a different chart does not by itself provide that gluing inverse.
4. **`preglue-error--proper-stage`: retain its proved status and update the scope evidence.** The new all-stage theorem transfers the same original exponential residual estimate to every retained presentation, including the base. Its rate precedes the strips and its amplitude precedes the neck, frame and tube choices. No extra generic duplicate node is needed.

If the active graph later chooses to expose the universal regional-state class theorem as its own atomic prerequisite, that exact theorem can be Formalized: it has no zero-existence premise. But it must not replace the intended selected-family application by a narrower implication and declare the full geometric construction complete. The current Conditional application node is the cleanest treatment consistent with existing blueprint policy and avoids duplicating the same result.
