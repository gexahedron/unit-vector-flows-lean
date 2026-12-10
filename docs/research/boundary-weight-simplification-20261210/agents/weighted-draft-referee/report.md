# Independent weighted-boundary draft referee

Reviewer: `/root/relative_law_independent`, 2026-12-10. Target contract pinned to `58abe02d`. Source-only review: no Lean, build, provisioning, cache copy, download, job, model consultation or subagent.

**Verdict:** the generic mathematical arguments are **ESTABLISHED under their written hypotheses**. There is one definite source-interface correction: the module's intended API is private as written. The exact native application is **NOT YET FORMALIZED**; it still needs the explicit carrier/collar/tagged-weight readbacks below. No blueprint cut or compiler/axiom acceptance is claimed.

## Findings by component

| Component | Verdict | Reason |
|---|---|---|
| Positive-collar weight constancy, draft:66 | ESTABLISHED | Pull local constancy back along the continuous positive curve. The interval `(0,r)` is preconnected, so its value is constant. The conclusion is proved, not assumed as a target premise. |
| Extension, draft:75–150 | ESTABLISHED under explicit collar facts | Finite added tags form a closed subset in T1 X, so the native complement is open. At native points use the original locally constant function; at an added point its entire supplied neighborhood collar has the same value. Injectivity makes the chosen end preimage unambiguous. |
| Finite exponent-two algebra, draft:160 | ESTABLISHED | Group the full finite tagged sum by actual weight. Each even fibre contributes `(n+n)•k=0`. There is no field specialization or discarded multiplicity. |
| Clopen-fibre parity, draft:202 | ESTABLISHED | Each fibre is an original open subspace and is compact because it is closed. The inherited open-subspace atlas has boundary equal to the old boundary preimage. The explicit equivalence retains the original boundary point and weight equation. Pinned TauCeti parity then applies. |
| Full weighted boundary sum, draft:235–269 | ESTABLISHED under written topology/finiteness/readout hypotheses | The characteristic-two ring specialization supplies exponent-two addition. The final equivalence reindexes the entire boundary, not its image in a set of maps or coefficients. |
| Exported Lean API | CORRECTION REQUIRED | `module` followed by plain `noncomputable section` leaves declarations private by default in Lean 4.36. Explicitly export the intended API before attempting a consumer/audit. |
| Actual native parity application | GAP IN SOURCE ASSEMBLY | No theorem in this draft identifies its complement subtype, curves, full boundary equivalence and values with the actual retained homotopy objects. These are listed precisely below. |
| Composition/identity/dh+hd term identity | OUTSIDE SCOPE | Neither the generic sum nor extension proves the component class/weight comparisons or identity count. Those actions remain required. |

## Source correction actually verified

`WeightedBoundaryDraft.lean` has `module`, two public imports and then `noncomputable section`; it has no public declaration section. Pinned Lean 4.36 `Lean/Elab/DeclModifiers.lean:77–85` defines inferred visibility using `env.isExporting`, and lines 102–105 explicitly state that module declarations outside a public section are private by default. A public import does not export the file's subsequent declarations.

The future canonical source should use the project's explicit pattern:

```lean
@[expose] public noncomputable section
```

or mark the intended heads public individually. A fresh audit must check the actual exported names, owners and declaration kinds, and enumerate all actual-origin declarations, including private/generated helpers. Public exposure is an interface correction; it does not establish that the draft elaborates. Other elaboration/coercion/typeclass details remain untested.

## Same-space extension: the mathematical proof

Let `F=range ends`, `I=X\\F`, and let `w:I→A` be the original locally constant weight. For each supplied added tag `e`, pull w back to `(0,r_e)` along its same curve. This is locally constant on a preconnected interval, hence constant. Define the end value using its midpoint; equality at every positive point proves that the midpoint does not normalize or replace the coefficient.

Set W=w on I and give each end its derived collar value. Since F is finite and X is T1, I is open. Thus local constancy at a native point transfers directly through its open subtype inclusion. At an end, the assumed collar image is a neighborhood and W is constant on its whole image, including zero. Hence W is locally constant in the SAME total topology.

The draft does not derive continuity/neighborhood coverage of a native recovery curve. `range_mem_nhds` is substantial geometry supplied by the existing collar/topology obligations. Merely having a curve converge to the end would not justify dropping that field in this general extension lemma. See the counterexample file.

For each a, W⁻¹(a) is clopen. It is a compact open submanifold with its inherited atlas. Its boundary is exactly the original boundary points with value a, retaining every point rather than taking an image quotient. The pinned unweighted parity theorem gives an even number of these points. Grouping the original finite boundary sum by a gives zero in exponent-two addition. This argument needs no orientation, smooth atlas, constancy of the full integral class on the whole compactification, or separate finite-total-weight-image assumption.

## Exact native adapters still required

These are source/readback obligations, not licensed extra geometric assumptions. They should be derived from the existing named parents; they cannot be silently appended as new premises while crediting a cut.

1. **One topology and original native carrier.** Instantiate X with the SAME compactified homotopy carrier/topology of parameter-convergence-topology and parameter-boundary-topology. Identify the original unbroken `τ≥0` native space with `Native ends` by its literal inclusion or an explicit map/τ-preserving homeomorphism. A merely setwise correspondence does not transport local constancy or curve continuity.
2. **Remove only added tags.** Here F consists of composition and interior end-breaking tags. The identity-face `τ=0` solutions already belong to the unbroken native carrier and stay in I. The compactification must not contain a second tagged copy of the same identity points. Supply injectivity and `F⊆boundary X` from the exact tagged construction. Equal strip maps or equal weights do not merge tags.
3. **Finite full boundary.** Use the exact finite configuration/count carriers, or TauCeti's finite-boundary theorem plus the full tagged-boundary equivalence. `[Fintype Boundary]` is bookkeeping, not a new analytic premise once the compact Hausdorff one-manifold is supplied. Finite added E similarly follows from its injection into that boundary.
4. **Supplied recovery curves.** Package each SAME composition/end-breaking recovery in the half-open parameter, retaining its original corrected maps, normalization/phase, full chords, c*, delta and coefficient label. Prove continuity, zero-end equality, positive-native membership and neighborhood coverage from the actual collar/coverage actions. Restricting a threshold must retain that family.
5. **Actual joint native weight.** Instantiate w with evaluation of the SAME retained character on the original labelled class. The still-Open parameter-weight-constancy theorem must concern the joint `(τ,u)` native topology, including the relative `τ=0` topology. Fixed-τ class constancy alone does not supply it. Units may be extended first and then coerced literally to the same field, or that literal field-valued coercion may be extended directly.
6. **Added-end weight readback.** Use `extension_collar` to prove that W at each added boundary tag is exactly the actual native weight of its supplied collar strips. The equality at ALL positive collar parameters already follows in the draft; no separate broken-class or product formula is needed for this parity step.
7. **Identity-collar readback.** `extension_native` preserves the value already assigned to the native `τ=0` point, but the active target speaks of weights of collar strips. Add the short readback that the same identity collar's native weights equal this value: pull w back along its continuous curve `[0,r)→I`; preconnectedness makes the pullback constant, including at zero. This uses the existing local constancy and same identity collar, not the separate assertion that its coefficient is one.
8. **Full boundary and sum readback.** Supply an equivalence B ≃ boundary X for the ENTIRE identity/composition/input-breaking/output-breaking tagged carrier and prove `nativeBoundaryWeight b = W (e b)` using items 6–7. The draft's final theorem sums `W(e b)`; it does not itself prove equality with an independently defined boundary-weight function. Then finite-sum substitution yields the exact active parity statement without changing multiplicities.

The target's two parents remain Open. Their stated conclusions include the relevant actual topology/collars and original local constancy; no new PDE estimate, geometric family or coefficient selection is indicated by the generic argument. Nevertheless, the precise typed adapters and combined native consumer have not been supplied by this draft and must be checked before promotion. Their status is not inferred from the absence of `sorry`.

## Pinned signatures independently read

- TauCeti commit `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`, `Geometry/Manifold/Boundary/OneDimensional.lean:725`: `even_ncard_boundary_euclideanHalfSpace_one` requires compactness, Hausdorffness and `ChartedSpace (EuclideanHalfSpace 1)`. It requires no additional smoothness structure.
- mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Geometry/Manifold/IsManifold/InteriorBoundary.lean:470`: `boundary_open` identifies the boundary of the inherited open-subspace atlas with the original boundary preimage. This section has only the original ChartedSpace assumptions.
- `Topology/LocallyConstant/Basic.lean:85,98,136,151`: eventual equality, continuous pullback and constancy on a preconnected domain; lines 70–78 give open/closed/clopen fibres.
- `Topology/Maps/Basic.lean:714`: an open embedding maps point-neighborhood filters to the ambient point-neighborhood filter.
- `Algebra/BigOperators/Group/Finset/Basic.lean:264`: the multiplicative fibrewise grouping theorem with its generated additive counterpart has exactly the maps-to/finite-image premise used by the draft.
- `Data/Fintype/Card.lean:394`, `Data/Set/Card.lean:662`, and `Algebra/CharP/Two.lean:52` supply the finite-fibre cardinality, subtype ncard and literal characteristic-two equation.

Actual warm source revisions and source hashes are in `source-bindings.json`. No imported implementation or current library head is substituted for the pinned files.

## Counterexamples and acceptance boundary

`counterexamples.md` gives elementary counterexamples to three unlicensed shortcuts: deleting native local constancy, replacing the full tagged boundary by an image set, or dropping generic collar neighborhood coverage. None contradicts the draft with all its written hypotheses.

Current formalization credit and net Open-obligation reduction from this draft: **zero**. After exporting its API, future acceptance still requires fresh owned-root elaboration, exhaustive actual-origin/public-kind/Std3 auditing, and independent exact-native contract/evidence review. No composition/identity term identification is discharged here.
