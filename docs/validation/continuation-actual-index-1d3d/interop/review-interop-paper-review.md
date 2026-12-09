# Author contract check: finite-H cross-PR candidate

**Result: source-level composition checked; uncompiled.** This is the candidate author's check, not an independent review. Independent review is delegated to the sibling source reviewer. No source outside this documentation candidate and its provenance files was modified for this integration.

## Bound artifacts

- Candidate: `FiniteHJointRelativeIndexInterop.lean`, SHA-256 `c7cee49f19378cb57e94de4dffd7804746190e3cfd4c799964e61357ede7d1d8`, 368 lines.
- Dependency manifest: `dependency-manifest.json`, SHA-256 `eaf36f6d8d13c21034361ccdd815d601b293f32fe2cddb5e0ed7d62bb3b2f920`.
- Exact absent peer dependency snapshots are listed and hashed in that manifest. No snapshot was changed from the fetched Git blob bytes.

## Public contract checks

1. The generic helper's `Feature` is exactly the retained record's `Point × (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)`. Its `FeatureJet` is the corresponding value/first-jet product. The peer theorem is instantiated with `X = Feature`; the existing same-section equality theorem uses `Z = FeatureJet`. Explicit finite-dimensional continuous-linear-map instances and the constructed `ProperSpace FeatureJet` cover the latter theorem's typeclass input without adding a premise.
2. The coefficient call passes the original `W`, `forward`, form, both continuation families, both base Hilbert parameters, `S`, and reference neck. Every subsequent argument is the corresponding projection of the same `FiniteHJointPhysicalReadout`: readout, smoothness, clock, clock smoothness, compact feature, feature smoothness, clock identity, physical identity, background, domain, bounded-composition property, first-jet identity and coefficient-domain inclusion. The record's open-domain proof is used by section construction. The larger source cap is exactly `|T| + 2`.
3. The resulting G/F functions and their smoothness witnesses are existential outputs of this helper, rather than discarded proof-local data. The section and state linearization in the conclusion are `let` definitions from those exact functions and witnesses, with the maintained `|T| + 3` support margin. Native G/F readbacks are also returned.
4. The existing `finiteH_jointReference_eq_of_samePhysicalSection` returns `DΣ = DΨ` and `L = DΨ`. The helper returns `DΣ = L` by composing the first equality with the inverse of the second. There is no reversal of the index difference and no use of an assumed desired index equality.
5. The final theorem calls the paired original physical producer with all original arguments unchanged. Its physical conjunction is `hMap ∧ hEnds ∧ hSides ∧ hTrace0 ∧ hTrace1 ∧ hSmooth ∧ hZero ∧ hModel ∧ hResidual`. Thus the smoothness projection is five `.2` projections then `.1`; the zero projection is six `.2` projections then `.1`; the residual is eight `.2` projections. These are exactly the projections in the candidate.
6. `hω` is constructed for `NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)`. Inspection of the actual abbreviation and the maintained symplectic theorem shows that this is definitionally the original product form used by `Family`. Its two factors are `nativeLiftedCollarForm` and `sphereProductForm (RemainingDart edge)`. The candidate does not introduce a comparison with a different form.
7. For the final pair, `C i` is chosen from the retained readout already attached to `S i`; it does not choose another tube. Each `Gcoef i`/`Fcoef i` is constructed at the original `(T i,c i)` from the original two families. The literal `Σ i` and `L i` in the public statement and proof have identical definitions.
8. The final slice equality evaluates at the known `S.zero_mem_region`, then composes with the original physical zero equality. Both Fredholm conclusions and both relative-index conclusions are obtained solely by replacing the original physical derivatives with their equal operators. The original `BOrig` expression is unchanged, including both clocks, the complete original strips and the full common chords.
9. The retained physical boundary tangent clauses, actual weighted residual and actual strip-jet derivative readback remain public. There is no assumed absolute grading, arbitrary chart equivalence, replacement end pair, choice of smaller weight, shortened neck, or reselection of an original perturbation in the candidate.
10. The fixed-state operator is the scope of the Fredholm/index formula. The joint section is smooth in the neck and both Hilbert parameters, but this candidate does not claim Fredholmness of the unrestricted full joint derivative. It also does not identify an arbitrary earlier atlas existential with the constructed section.

## Review corrections made before freezing

The independent reviewer identified the unqualified `NativeCylindricalTestWindow` lookup in the first namespace. The final candidate explicitly opens `_root_.JainFirst.Pairwise`. The author also supplied the concrete finite-dimensional/ProperSpace instances in both namespaces, following the maintained Cartesian linearization. These are source-level elaboration repairs; neither has yet been validated by Lean.

## Validation limit

There are two expected standard-axiom guards in the candidate, but neither guard has run. The three unavailable imports are deliberately confined to the documentation candidate and snapshots. The owned implementation inventory, `Audit`, and contribution manifest are unchanged by this draft. The remaining requirement is compilation and acceptance of the actual assembled peer/own graph, followed by the existing public-contract audit; there is no claimed completed gate.
