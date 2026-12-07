# Regional trine compact escape: independent source and audit review

Reviewer: `/root/trine_class_design`.

Disposition: **source review passes; compiler acceptance remains pending**.

This reviewer independently reviewed the separation, finite-carrier and original-packet consumer modules and the exhaustive audit. This reviewer authored `NativeTrineRegionalEscape.lean`, so the discussion of that file is a proof-design consistency check, not an independent review of its implementation. The other reviewer must supply independent coverage of that implementation. No compiler was run during this review and no originating-declaration total is asserted.

## Exact source bindings

All paths below are relative to the repository root.

| Source | SHA-256 | Review scope |
| --- | --- | --- |
| `JainFirst/Pairwise/NativeTrineRegionalSeparation.lean` | `8aebade35f6ccb8cacb53b87fca998e1e8ddf795166462ff58bed64452ad991d` | Independent mathematical/source review |
| `JainFirst/Pairwise/NativeTrineRegionalEscape.lean` | `8fef1a50e0c7e308f734199dc5fbcc75f64e695ae67913bc4b6f2fd81ff12955` | Authored by this reviewer; design consistency only |
| `JainFirst/Pairwise/NativeTrineRegionalEscapeFinite.lean` | `f91afa92d69f244d54973252a8444056bdb2f151ca1fd126cb272eec59e00d6f` | Independent mathematical/source review |
| `JainFirst/Pairwise/NativeTrineRegionalEscapeSelected.lean` | `83b8e1a2afb104263fb50b890b44d2616da181b1befa8167fb6138b67567f53f` | Independent mathematical/source review |
| `JainFirst/Pairwise/NativeTrineRegionalEscapeAudit.lean` | `43b9e2ef9a144a0b8126fe282d2b230fa19b43b2c1e693abf9d9ef2d6e0e62dc` | Independent audit-source review |
| `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` | `9e1d137e40788577cf94349de9b970f2993d8bb96be147d10f05afaa45709453` | Original-topology and scope comparison |

## Separation proof

The right component supplies two fixed distinct values at the same transverse time. Writing their distance as `d > 0`, the existing arbitrary-regional-zero convergence theorem bounds each translated corrected value by `d / 4` from its original value. The triangle inequality gives a corrected separation strictly greater than `d / 2`. The proof uses the right (`.2`) convergence conclusion and the original `+ℓ` shift. The compact window is `max |s₀| |s₁|`, so both chosen source positions satisfy the window hypothesis.

The two-component theorem reuses the already proved left regional separation. It takes the minimum of the two positive gaps and intersects their eventual neck conditions. Both inequalities concern the same regional zero `C` and the same norm-bound hypothesis. The longitudinal positions use `-ℓ` on the left and `+ℓ` on the right, exactly as required by the existing two-level quotient separation theorem.

No positivity of the norm envelope is smuggled in: existence of a zero satisfying its stated norm bound is the only use of its sign. No old right-inverse bound, new choice of correction, class identity, energy equality or Fredholm realization occurs in the hypotheses or proof.

## Original native topology and proof design

The manuscript explicitly gives strip maps the compact-open topology on the compactified strip square. `Floer/StripTopologyCore.lean` gives native strips the topology induced by their actual compactified continuous maps and then gives `StripModuli` the actual translation-quotient topology. For the compact square, the uniform continuous-map metric used by the separation lemma represents that same compact-open topology.

The reused `exists_open_stripModuli_avoiding_two_separations` constructs open neighborhoods using the native quotient map. It quantifies over all translations and actual nonstationary strip representatives. It requires no Hausdorff quotient, smooth slice, chart inverse or compactification. Thus the finite-subcover argument excludes a prescribed compact subset of precisely the original unbroken quotient; it does not substitute a completed-zero space or a different quotient topology.

The filtered nonconvergence conclusion correctly uses the constructed avoiding open neighborhood. Cocompact convergence alone would not justify every such conclusion without extra topological hypotheses, but the proof does not make that inference.

## Complete-carrier and same-witness review

`NativeTrineRegionalEscapeFinite` uses `eventually_all` over the complete `TrineHeightBrokenConfigurations D`. It retains `A.branches`, `A.zeros`, `A.bound`, the original outer chord pair and the literal recovery map. The theorem with a supplied nonstationarity threshold keeps that threshold and its quotient representatives, then restricts to a later neck. It never replaces the family or selects another recovery.

The autonomous corollary obtains nonstationarity from the existing theorem for the same `A`, then takes a maximum with the requested lower threshold `N₀`. Associativity differences among proofs of neck inequalities are proof-irrelevant; no equality of independently selected mathematical data is needed. The result remains valid for an empty complete carrier.

`NativeTrineRegionalEscapeSelected` projects the correct field of `OriginalLocalPacket`: whole isolated-fibre finiteness for the original `globalTrine/globalEquators` labels. The supplied height datum gives the complete four-chord carrier through `prescribedHeightChordEquiv`. `trineHeightBrokenConfigurations_finite` then derives full broken-carrier finiteness. No energy cutoff or chosen finite subcarrier is introduced. Neither consumer calls the original selector again or changes `F`, `a`, `δ`, `rate`, or `A`.

The positive weight `hδ` is explicit in the actual native recovery consumers, as required by the proved energy/recovery constructor. The map-only separation and arbitrary exact recovery implications correctly need only `0 ≤ δ`.

## Exhaustive audit review

The source contains exactly thirteen public theorem heads across the four implementation files, in counts `2 + 6 + 3 + 2`. A read-only independent source scan matched all thirteen fully qualified names against the audit's required list and found no duplicates or missing heads.

The audit checks four unique implementation owners, nonempty required lists, direct public imports and direct `import all` entries. It derives declaration inventories by actual module ownership using `getModuleIdxFor?`, rather than by a namespace prefix. Consequently private and generated declarations belonging to the four implementations are included. Required public heads must be nonprivate, visible in the exporting environment, owned by the exact specified module, and kernel theorems.

Every discovered originating declaration is passed to Lean's transitive `collectAxioms`. The allowed set is exactly `propext`, `Classical.choice`, and `Quot.sound`; an unexpected axiom throws an error. This review also checked the pinned Lean 4.36 implementation of `collectAxioms`, which explicitly uses a nonexporting environment for recursive collection. Thus not separately installing the audit's `fullEnv` before calling this API is not a defect. Import-all supplies the full implementation environments for inventory and private-origin checks.

The emitted row marker is `NATIVE_TRINE_ESCAPE_AXIOMS`; owner summaries use `NATIVE_TRINE_ESCAPE_ORIGIN`. The summaries report observed declaration and private counts rather than inventing a fixed total. Successful execution and a parser that independently verifies all four owners, all thirteen required heads and every emitted row remain necessary acceptance gates. Source review alone does not establish an observed audit result.

The absence of `@[expose]` before these implementation sections is not a source defect: the exported API consists of theorems in `public noncomputable section`, and the audit explicitly checks export visibility and declaration kinds.

## Action and manuscript boundary

This package proves a substantive missing arbitrary-bound regional-zero compact-escape implication and discharges its finite-carrier premise on the original selected local datum. It does not construct Claude's coherent family or identify a newly supplied abstract family with that particular producer. Consequently `collar-coverage--trine-coherent-compact-escape` must retain its existing full statement and remain Open until the actual coherent-family attachment is established.

No injectivity, collar parametrization, boundary coverage, properness of a gluing map, class addition, index-two construction, or full compactification follows merely from this escape theorem. The reviewed source does not claim them. No manuscript edit is indicated by this contribution.

## Remaining verification

Fresh strict compilation of all five exact sources, complete compatible dependency evidence, actual exhaustive-audit execution, and independent verification of the resulting receipt/artifact packet remain pending. The source hashes above must be rechecked if any file changes. The independent review of the authored Escape implementation must be supplied by another reviewer.
