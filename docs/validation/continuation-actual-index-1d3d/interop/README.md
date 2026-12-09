# Finite-H joint-section index integration candidate

**Status: uncompiled source candidate.** This directory is a reviewable cross-PR integration target. It is excluded from the owned `JainFirst` implementation roots, contribution manifest and `Audit`. Neither the candidate nor its embedded axiom guards has been executed. Source review does not promote either blueprint action.

`FiniteHJointRelativeIndexInterop.lean` composes the original paired physical index theorem in PR #168 with the supplied-tube coefficient producer from peer PR #173. It keeps the actual coefficient functions in scope and constructs the joint section and state linearization from those same functions. The candidate has two public heads:

1. `JainFirst.Unconditional.ContinuationActualIndexAttachment.Interop.exists_finiteH_jointSection_of_retainedPhysicalReadout`
2. `JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_finiteH_originalJointRelativeIndex_of_originalPacketWeight`

The source SHA-256 is `c7cee49f19378cb57e94de4dffd7804746190e3cfd4c799964e61357ede7d1d8`. `dependency-manifest.json` records all exact source bindings described below. Its SHA-256 is `eaf36f6d8d13c21034361ccdd815d601b293f32fe2cddb5e0ed7d62bb3b2f920`.

## The preserved construction

For each original solution, the physical index producer returns a single completed tube `S`, its frozen section `Ψ`, and a retained `FiniteHJointPhysicalReadout S T`. The readout was constructed on that tube before either section was chosen. It has the larger source cap `|T| + 2` required by the joint coefficient producer, while the frozen index proof still uses its original `T + 1` feature. The two readouts already share the same positive radius. This candidate performs no further restriction or replacement of `S`.

The generic helper applies `moving_coefficients_of_retained_readout` to that exact readout. It retains the resulting `G`, `F`, and their smoothness witnesses in the public conclusion. Its `Σ` and `L` are literal `let` definitions:

- `Σ := S.spatialRelativeSection ... p₀ G F hG hF (|p₀.1| + 3)`.
- `L := S.spatialLinearization ... (fun x => G (p₀,x)) (fun x => F (p₀,x)) ...`.

The helper returns the native principal and zeroth readbacks for all parameters in the original neck neighborhood, smoothness of `Σ`, equality of its reference state slice with `Ψ` on the entire original state region, and the two exact linear identities

\[
D_x\Sigma(0,p_0)=L=D\Psi(0).
\]

The full-region identity uses the existing same-tube residual theorem: the relative moving gauge is the identity at the reference neck, the physical residuals agree on the dense smooth core, and continuity extends the equality to the original open region. No equality of indices or change-of-chart theorem is supplied as an input.

The final theorem obtains both readouts from `exists_finiteH_originalPhysicalRelativeIndex_withJointReadouts_of_originalPacketWeight`. It then applies the generic helper separately at `(T false,c false)` and `(T true,c true)`. Rewriting by the two actual derivative equalities proves the original relative formula for both `L` and the literal state derivatives of `Σ`:

\[
\operatorname{ind}D_x\Sigma_0(0,p_0)
-\operatorname{ind}D_x\Sigma_1(0,p_1)
=\operatorname{Maslov}(B_{\mathrm{Orig}}).
\]

`BOrig` is the unchanged `actualCollaredClosedDifference` of the two supplied original strips, with their independent original clocks. The theorem keeps the same original datum, both families, both fixed Hilbert pairs, both nonnegative necks (including zero), positive packet weight, full input and output chords, and complete physical boundary tangent statements. Smoothness covers all joint parameter directions. The displayed Fredholm assertions concern the state derivatives with the parameters fixed; this candidate does not assert Fredholmness of the full derivative in all Hilbert directions.

The peer theorem exposes existential coefficient functions and native readbacks. This candidate preserves those particular function witnesses in all subsequent constructions. It does not claim to recover the peer proof's hidden internal coefficient recipe or a pre-existing atlas section from the weaker outer `RetainedMovingNativeSectionAt` existential.

## Exact finite feature and form types

For the generic theorem, `D` is an arbitrary finite index type. The main theorem uses the original `RemainingDart edge`.

| Name | Literal type or definition |
| --- | --- |
| `Point` | `ℝ × ℝ` |
| `Fibre` | `(ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2))` |
| `Ambient` | `(ℂ × (Vec3 × Vec3)) × (D → Vec3)` |
| `Base` | `CobordismFixedBoundaryFeatures Fibre Ambient`, definitionally `ℝ × (Ambient × (Fibre →L[ℝ] Ambient))` |
| `Feature` | `Point × (ℝ × Base)` |
| `FeatureJet` | `Feature × (Point →L[ℝ] Feature)` |
| `Parameter` | `ℝ × (HilbertParameters × HilbertParameters)` |

The local finite-dimensional instances are the standard `ContinuousLinearMap.finiteDimensional` instances for these actual finite spaces. `ProperSpace FeatureJet` is supplied by `FiniteDimensional.proper ℝ FeatureJet`, following the maintained fixed Cartesian linearization. These are constructed instances, not new theorem hypotheses.

The final call uses the original `NativeCylindricalEdgeFirst.edgeForm`. That abbreviation is literally `nativeLiftedCollarForm.prod (sphereProductForm (RemainingDart edge))`. Consequently `hω` follows by taking `.isNondegenerate` of the product of `cylindricalTraceAmbientForm_isSymplectic` and `sphereProductForm_isSymplectic`. This is the same product form used by the original `Family` and dual selected-chart constructor. No abstract replacement form or form-comparison premise is introduced.

## Peer dependency provenance

The reviewed peer snapshot is [PR #173](https://github.com/gexahedron/unit-vector-flows-lean/pull/173), commit `296c03668280f3a7fe01d8da02beb4c224be055e`. Peer ownership remains action `continuation-analysis--parameter-sections`, issue #170. The snapshots retain the original bytes and original repository paths under `dependency-sources/`:

| Original module in `JainFirst.Pairwise` | Git blob SHA-1 |
| --- | --- |
| `NativeRelativeContinuationSectionMovingCoefficients` | `4a09262d8a14d6d47b9794abe4b2d722e560724f` |
| `NativeRelativeContinuationSectionJointReadout` | `3d514f97241018e41ed00aae01a28c3d68372457` |
| `NativeRelativeContinuationSectionMovingNormalize` | `05f47a09bb98489a8ccd3dff35c64538178ff85d` |

Every saved snapshot was independently byte-checked against its Git blob identifier before capture. The manifest includes SHA-256, byte count, original path, pinned URL, direct import modes and the five existing direct imports leaving this three-module subgraph. All three peer implementation modules are absent from this checkout's owned `JainFirst` tree. These documentation snapshots are not executable imports, owned implementation work or compiled evidence.

The own-checkout reference at capture is `4a15fa8348e92c93036a3d83c02d035822fe0e5f`; exact hashes of the two owned direct imports and the supporting contract definitions are in the manifest. The boundary list is source provenance, not a claim that the complete transitive binary graph was qualified.

## Later integration

Once the peer implementation is available and accepted, compare its supplied-tube interface and dependency hashes against this manifest. The proposed implementation module is `JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHJointRelativeIndexInterop`. Integration should retain the candidate's actual G/F witnesses and literal `Σ`/`L` definitions, then run the existing strict compiler and audit workflow on the assembled dependency graph. Any updated peer source requires review of that actual source; the captured snapshots do not authorize silently substituting a later implementation.

Until then this is a source-level composition with an explicit remaining Lean elaboration and compilation obligation. It has no accepted `.olean`, receipt or claimed axiom output. The parent contribution remains Open.
