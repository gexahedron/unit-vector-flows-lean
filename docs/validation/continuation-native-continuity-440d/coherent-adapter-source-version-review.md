# CoherentAdapter source and dependency version review

Status: source-only candidate. No Lean compiler run or proof acceptance is asserted.

## Exact candidate

- Path: `JainFirst/Unconditional/ContinuationNativeContinuity/CoherentAdapter.lean`
- Git blob: `81d5e0ca6b2055a73f41a5940fbb37e05960a7c1`
- Bytes: 11320
- SHA-256: `88f0d2c10bc2c8406b76ea63129eb32f3abfa642b2ab4cba4f7c178ad925c6f8`
- Own source reference: `4c01f80a336faaa1e3c1e8a994e189539d2487dd`
- Dependency JSON Git blob: `fa670feae761236250f7d42f1429328ca5de2f98`
- Dependency JSON SHA-256: `96801da60bb53bb12684621da88652bd5bf9d61bdb54fbbf9a76703db9f96b86`

The candidate has three named public theorems:
`continuousAt_carriedState_of_phaseNeighbourhood`,
`correctionAt_mem_original_region`, and
`continuous_nativeMap_of_coherentCorrections`.

## Actual supplied certificate and mathematical scope

The final theorem's C hypothesis was compared with the final local clause of
`FiniteFramedCorrections.exists_original_coherent_family` in PR #193
CoherentFamily.lean, Git blob `87252af420ed965100c27425a551a4cf55dda578`.
The clauses are exactly equal after expanding only the original local alias
S' to (S.later hN) and removing whitespace. This is a comparison of actual
source statements, not a replacement interface.

The theorem accepts the supplied S, N, hN, hPhaseNeck, actual phases F and
original local G, HasLocalGaugeNativeC1, V, p0, base equality and state-coordinate
continuity. It eliminates the local certificate pointwise. It neither invokes
the existential family/neck producer again nor chooses a global new gauge.

For each fixed member/base, the canonical map from the same GaugeDomain to
the same physicalPhaseGauge neighbourhood keeps the real neck unchanged.
The preimage of V.domain is open and contains that base. Its canonical subtype
lift lands in V.laterDomain N, so supplied coordinate continuity pulls back
there and transfers to ContinuousAt on the same GaugeDomain by the open
subtype inclusion. N is unchanged, including the endpoint.

The third conjunct of the actual finite-family correction_spec proves
regional membership of the same (S.later hN).correctionAt. The background
certificate is hOriginal.1; own EquationAdapter converts it to regional
readout continuity. Composing that readout with the same inverse-gauged state
and cancelling the original source equivalence proves continuity of the
literal restored tube.map on all Ici N. No final native-continuity premise,
new radius, different state, new phase, or new neck is introduced.

## Explicit phase version selection

The held PR #143 head is `25f9fa2018f6d182d0d38b7d9b98f9e15faa54ae`.
Its current PR body explicitly names primary proof candidate
`22ae26adfe77c13985f3ca9af270aec517201d19`, explains that the branch remains
held at the older checkpoint while later immutable candidates are validated,
and identifies successful integration source
`e781f88e356706c1aa09a6e30b2601e0ef811de2`.

A complete bounded directory comparison establishes that all 33 primary
implementation Git blobs at 22ae26ad are identical to those at e781f88e.
The two integration-only files are EquationPredecessor.lean and
EquationIntegrationAudit.lean; neither is in this dependency closure.

Root explicitly selected 22ae26ad for the proposed dependency union after
this source comparison. This is an explicit update from the phase pin named
by #193, whose source remains fixed at
`fad1dfdc9ab55bcd47ef39905b62b969df99fc2f`.
No branch ref or peer source was changed.

### Exact differences from the old named phase pin

| File | Held 25f9fa Git blob | Intended 22ae / integration e781 Git blob |
| --- | --- | --- |
| CompactNativeContinuity.lean | `23c51bca8d04ed3657701a6f0ac5c10a2471151b` | `f0299f8ed94acfdbaa0316683c8af17be0919c9f` |
| CompactPhase.lean | `6f6e023c978089b07621a9c61bab37d20a30d1d4` | `4bc6dcc539e97b1ab5f389447cbb0adc3856c061` |
| MovingNativeContinuity.lean | `9d869727fc58e2ba9c48b094969036ba3bdb91e4` | `a9254119299e71023191ca38eba84690e2ac2e68` |
| MovingPhase.lean | `8a32c3123a25c89637c0d1188d00464c5448f905` | `906948ccfecbd605715368429d021553ab726ae8` |
| NativePhaseContinuity.lean | `c210a7ce0333bb8c7c32351c2b8651b7004e32ac` | `fa200490372a93b546886fbad389beb22112b6da` |
| PaperPhaseContract.lean | `8c9e9744541db6b7852aefee8445fbfc108b19b6` | `00d1e51b4b3bcd13ef13c659b38b5eb24e459581` |
| PaperReferences.lean | `fe01e80745041fb290bda24cd3c9f73acac4c663` | `73872f7c99db1627ef05c0d9b9586c24a417af87` |
| ReferencePhase.lean | `3d8d9a4718bbedfb115b98dba854fb247c9a068c` | `ff6991a991a512a87ba6aa12d525920748017118` |

Only these repairs occur:

- Six modules open ContinuationBreakingPreglue so existing original names resolve.
- CompactNativeContinuity and MovingNativeContinuity qualify JainFirst.Floer.closedStrip.
- CompactPhase and MovingPhase replace insufficient simplification with the
  explicit original positive/negative shift function equalities in normalization proofs.
- NativePhaseContinuity opens TauCeti.
- ReferencePhase corrects coordinate-projection parentheses, supplies a
  change step, and includes ContinuousMap.coe_mk in the existing zero-shift simplification.

There is no import, public record-field, binder, declared statement or
hypothesis text change. PaperPhaseContract.lean differs by exactly one
namespace-open line. Thus OriginalPhysicalPhaseSlice, its functional,
functional_surjective and same_gauge_continuity interfaces used by #193
PhaseContinuity and by this adapter are unchanged at source level.
The fresh combined compiler gate remains necessary; old and new source
versions must never be conflated in receipts.

## Minimal new source closure and existing dependencies

Direct imports are own EquationAdapter and peer PhaseFinite.
The closure adds exactly 11 ContinuationCoherentCorrections modules from
fad1dfdc and 33 ContinuationPhysicalPhase modules from 22ae26ad.
Every source body was hashed and its computed Git blob identity matched the
immutable directory entry. The JSON lists all 44 paths, Git blobs,
source SHA-256 values, sizes and source commits.

Both added namespaces are absent from baseline main
`57f24704ded209067fedc2274e8fd002353759b1` and observed current main
`d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231`.
Their complete Unconditional tree is identical:
`1002621ca687e2307c30c0cc124720d8397e20bc`.

The 26 external JainFirst imports were checked. Twenty-five exist at both
main pins with identical Git blobs. The sole absent external import is
ContinuationEquationContinuity.EquationNativeContinuity; reuse the existing
reviewed PR #134 source union at `ce64be11f681e2d7f4a14d503af8c8fc723df174`.
No extra Pairwise or Floer source copy is needed.
In particular NativeCylindricalIndexTwoBoundaryForwardGaugePullback is
already blob `2fc34d438fc41f9d03654d003e4ee66e0cba80a0` in both main pins.

The closure excludes peer Main, CoherentFamily and other unneeded #193
entry-point assemblies, all peer audit roots, manifests, claims and evidence
packets, and both phase integration-only files.

## Coordination and acceptance boundaries

PR #143 requires its original full-fibre readout and the native C0 projection
of the same C1 certificate to remain explicit. Its integration branch must not
be merged wholesale or used to import predecessor ancestry into main.
The primary deduction is separate from its equation integration adapter.

The #193 coordination comment identifies the old phase record literally;
the version update here is justified by the unchanged source interface and
the intended-primary declaration, not by reinterpreting a phase record.
The later #213 comment also warns against identifying an arbitrary
OriginalPhysicalPhaseSlice with concrete constructors without its original
geometric comparison. This candidate makes no such identification and keeps
the same supplied F throughout.

The phase PR still reports original-archive binding pending and remains Open.
No phase archive was downloaded, no evidence status was promoted, and no
primary, validation or peer branch was mutated for this candidate.

Before incorporation or acceptance, independently review this candidate and
the exact dependency map, compile the exact union fresh, extend the owned
exhaustive audit to the new origin and all three named theorem heads, execute
that audit, and reconcile the original receipts and artifact bodies.

Sources read:
- https://api.github.com/repos/gexahedron/unit-vector-flows-lean/pulls/143
- https://api.github.com/repos/gexahedron/unit-vector-flows-lean/issues/143/comments?per_page=100
- immutable directory and blob endpoints at the source pins above.

## Complete bounded source diff

### CompactNativeContinuity.lean

```diff
@@
  24|24 open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  25|25 open JainFirst.Unconditional.ContinuationBreakingFrames
+ |26 open JainFirst.Unconditional.ContinuationBreakingPreglue
  26|27 open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  27|28 open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
@@
  81|82     ContinuousOn (fun q : G.neighborhood ↦
  82|83       (F.comparison q.val).toContinuousLinearEquiv.toContinuousLinearMap) N := by
- 83|   have hz₀ : F.phase.anchor ∈ closedStrip :=
+ |84   have hz₀ : F.phase.anchor ∈ JainFirst.Floer.closedStrip :=
  84|85     Ioo_subset_Icc_self F.phase.anchor_mem.2
  85|86   have hreference : negativeEndPoint F.neck F.phase.anchor ∈ openStrip := by
@@
  250|251     ContinuousOn (fun q : G.neighborhood ↦
  251|252       (F.comparison q.val).toContinuousLinearEquiv.toContinuousLinearMap) N := by
- 252|   have hz₀ : F.phase.anchor ∈ closedStrip :=
+ |253   have hz₀ : F.phase.anchor ∈ JainFirst.Floer.closedStrip :=
  253|254     Ioo_subset_Icc_self F.phase.anchor_mem.2
  254|255   have hreference : positiveEndPoint F.neck F.phase.anchor ∈ openStrip := by
```

### CompactPhase.lean

```diff
@@
  23|23 open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  24|24 open JainFirst.Unconditional.ContinuationBreakingFrames
+ |25 open JainFirst.Unconditional.ContinuationBreakingPreglue
  25|26 open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  26|27 open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
@@
  81|82       intro z hz
  82|83       simpa only [negativeEndPoint_eq_sub] using hcentre R₀ le_rfl z hz
- 83|     normalized := by simpa only [negativeEndPoint_eq_sub] using hnorm
+ |84     normalized := by
+ |85       have hshift : (fun z : Point ↦ z - (R₀, 0)) = negativeEndPoint R₀ := by
+ |86         funext z
+ |87         exact negativeEndPoint_eq_sub R₀ z
+ |88       rw [← hshift] at hnorm
+ |89       exact hnorm
  84|90     physical_covector_smooth := by simpa only [negativeEndPoint_eq_sub] using hsmooth }
  85|91   exact ⟨{ neck := R₀, start_le := hR₀, phase := phase, width_neck := hlarge }⟩
@@
  208|214       intro z hz
  209|215       simpa only [positiveEndPoint_eq_sub] using hcentre R₀ le_rfl z hz
- 210|     normalized := by simpa only [positiveEndPoint_eq_sub] using hnorm
+ |216     normalized := by
+ |217       have hshift : (fun z : Point ↦ z - (-R₀, 0)) = positiveEndPoint R₀ := by
+ |218         funext z
+ |219         exact positiveEndPoint_eq_sub R₀ z
+ |220       rw [← hshift] at hnorm
+ |221       exact hnorm
  211|222     physical_covector_smooth := by simpa only [positiveEndPoint_eq_sub] using hsmooth }
  212|223   exact ⟨{ neck := R₀, start_le := hR₀, phase := phase, width_neck := hlarge }⟩
```

### MovingNativeContinuity.lean

```diff
@@
  25|25 
  26|26 open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
+ |27 open JainFirst.Unconditional.ContinuationBreakingPreglue
  27|28 open JainFirst.Unconditional.ContinuationBreakingFrames
  28|29 open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
@@
  104|105     ContinuousOn (fun q : G.neighborhood ↦
  105|106       (F.alignment q.val).toContinuousLinearEquiv.toContinuousLinearMap) N := by
- 106|   have hz₀ : F.phase.anchor ∈ closedStrip :=
+ |107   have hz₀ : F.phase.anchor ∈ JainFirst.Floer.closedStrip :=
  107|108     Ioo_subset_Icc_self F.phase.anchor_mem.2
  108|109   have hreference : negativeEndPoint F.neck F.phase.anchor ∈ openStrip := by
@@
  281|282     ContinuousOn (fun q : G.neighborhood ↦
  282|283       (F.alignment q.val).toContinuousLinearEquiv.toContinuousLinearMap) N := by
- 283|   have hz₀ : F.phase.anchor ∈ closedStrip :=
+ |284   have hz₀ : F.phase.anchor ∈ JainFirst.Floer.closedStrip :=
  284|285     Ioo_subset_Icc_self F.phase.anchor_mem.2
  285|286   have hreference : positiveEndPoint F.neck F.phase.anchor ∈ openStrip := by
```

### MovingPhase.lean

```diff
@@
  27|27 
  28|28 open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
+ |29 open JainFirst.Unconditional.ContinuationBreakingPreglue
  29|30 open JainFirst.Unconditional.ContinuationBreakingFrames
  30|31 open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
@@
  106|107         simpa only [negativeEndPoint_eq_sub] using hcentre R₀ le_rfl z hz
  107|108       normalized := by
- 108|         simpa only [negativeEndPoint_eq_sub] using hJone
+ |109         have hshift : (fun z : Point ↦ z - (R₀, 0)) = negativeEndPoint R₀ :=
+ |110           funext (negativeEndPoint_eq_sub R₀)
+ |111         rw [← hshift] at hJone
+ |112         exact hJone
  109|113       physical_covector_smooth := by
  110|114         simpa only [negativeEndPoint_eq_sub] using hJsmooth }
@@
  247|251         simpa only [positiveEndPoint_eq_sub] using hcentre R₀ le_rfl z hz
  248|252       normalized := by
- 249|         simpa only [positiveEndPoint_eq_sub] using hJone
+ |253         have hshift : (fun z : Point ↦ z - (-R₀, 0)) = positiveEndPoint R₀ :=
+ |254           funext (positiveEndPoint_eq_sub R₀)
+ |255         rw [← hshift] at hJone
+ |256         exact hJone
  250|257       physical_covector_smooth := by
  251|258         simpa only [positiveEndPoint_eq_sub] using hJsmooth }
```

### NativePhaseContinuity.lean

```diff
@@
  14|14 @[expose] public noncomputable section
  15|15 
- 16| open Function Manifold MeasureTheory Metric Set
+ |16 open Function Manifold MeasureTheory Metric Set TauCeti
  17|17 open scoped ContDiff ENNReal Manifold Topology
  18|18 
```

### PaperPhaseContract.lean

```diff
@@
  31|31 open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  32|32 open JainFirst.Unconditional.ContinuationBreakingFrames
+ |33 open JainFirst.Unconditional.ContinuationBreakingPreglue
  33|34 open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  34|35 open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
```

### PaperReferences.lean

```diff
@@
  29|29 
  30|30 open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
+ |31 open JainFirst.Unconditional.ContinuationBreakingPreglue
  31|32 open JainFirst.Unconditional.ContinuationBreakingFrames
  32|33 open JainFirst.Pairwise.NativeCylindricalSelectedComparison
```

### ReferencePhase.lean

```diff
@@
  89|89 theorem centre_tube {z : Point} (hz : z ∈ componentPhaseWindow D.width) :
  90|90     S.tube (z - (a₀, 0), 0) = stripMap u.map z := by
- 91|   have hc : stripMap (S.map 0) (z - (a₀, 0)) = S.tube (z - (a₀, 0), 0) :=
- 92|     (S.map_zero (stripParameter (z - (a₀, 0)).1,
- 93|       chordParameter (z - (a₀, 0)).2)).trans (S.compactTube_pullback (z - (a₀, 0)) 0)
+ |91   have hc : stripMap (S.map 0) (z - (a₀, 0)) = S.tube (z - (a₀, 0), 0) := by
+ |92     change (S.map 0) (stripParameter ((z - (a₀, 0)).1),
+ |93       chordParameter ((z - (a₀, 0)).2)) = S.tube (z - (a₀, 0), 0)
+ |94     exact (S.map_zero (stripParameter ((z - (a₀, 0)).1),
+ |95       chordParameter ((z - (a₀, 0)).2))).trans (S.compactTube_pullback (z - (a₀, 0)) 0)
  94|96   exact hc.symm.trans (D.centre z hz)
  95|97 
@@
  98|100     D.chart_source D.chart_graph a₀
  99|101   intro z hz
- 100|   simpa only [shiftedPhysicalMap, sub_zero, show ((0 : ℝ), (0 : ℝ)) = (0 : Point) from rfl]
+ |102   simpa only [shiftedPhysicalMap, ContinuousMap.coe_mk, sub_zero,
+ |103     show ((0 : ℝ), (0 : ℝ)) = (0 : Point) from rfl]
  101|104     using D.centre_tube (D.test_support hz)
  102|105 
@@
  105|108     D.chart_source D.chart_graph a₀
  106|109   intro z hz
- 107|   simpa only [shiftedPhysicalMap, sub_zero, show ((0 : ℝ), (0 : ℝ)) = (0 : Point) from rfl]
+ |110   simpa only [shiftedPhysicalMap, ContinuousMap.coe_mk, sub_zero,
+ |111     show ((0 : ℝ), (0 : ℝ)) = (0 : Point) from rfl]
  108|112     using D.centre_tube (D.test_support hz)
  109|113 
```

