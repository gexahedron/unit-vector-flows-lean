module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscFenceSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalNearestProbeGeometry
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingDiscReadoutMarks
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingOccupiedUniform
public import Mathlib.Topology.UniformSpace.UniformApproximation
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerProbe
import all JainFirst.StripCompactnessRescaling

/-! Original occupied-lens probes at an internal disc junction.

The nearest comparison is against every direct child at the parent
mark. Actual retained old-chart alternatives exclude all auxiliary
finite exceptions for a nonzero occupied limit. The actual original
maps and the already chosen readout stay on their selected clock. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

private theorem signed_offset_continuous (top : Bool) :
    Continuous (compactBoundaryPhysicalOffset top) := by
  cases top
  · exact continuous_id
  · exact continuous_neg

private theorem signed_offset_zero (top : Bool) :
    compactBoundaryPhysicalOffset top 0 = 0 := by
  cases top <;> simp [compactBoundaryPhysicalOffset]

section Geometry

variable {E H M ρ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u δ N} {roots : ρ → NativeBubbleRootDatum form}

/-- A nonzero signed occupied-lens limit of a probe nearest to an
actual direct child avoids the exact finite exceptions of the same
source-retaining fence packet. The nearest comparison includes all
direct children at this mark, including plane children. -/
theorem CylindricalPackedDiscOrderedFences.nearest_direct_child_probe_avoids_occupied_exceptions
    {inner outer : Fin N} {top : Bool} {q : R2} {shift : ℕ → ℝ}
    (C : CylindricalPackedDiscOrderedFences P inner outer top q shift)
    (F : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows F)
    {zParent : ℂ} (hParent : F.parent inner = some (outer,zParent))
    (points : SignedBoundaryNeckMiddleIndex C.m → Fin N → Option ℂ)
    (hSources : ∀ i j, IntermediateLensOldChart (P.center inner ∘ C.select)
      (P.center j ∘ C.select) (C.width i.1) (P.scale j ∘ C.select)
      (P.attachment j) (points i j))
    (hF : ∀ i z, z ∈ C.F i ↔ z = 0 ∨
      ∃ j, points i j = some (compactBoundaryPhysicalOffset top z))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (i : SignedBoundaryNeckMiddleIndex C.m)
    {x : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hProbe : Tendsto (fun n ↦ compactBoundaryPhysicalOffset top
      ((x n-P.center inner (C.select (τ n)))/(C.width i.1 (τ n):ℂ))) atTop (𝓝 z))
    (hClosest : ∀ j, F.parent j = some (outer,zParent) → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (C.select (τ n))) ≤
        dist (x n) (P.center j (C.select (τ n)))) :
    z ∉ C.F i := by
  intro hMem
  rcases (hF i z).1 hMem with hZero | ⟨k,hk⟩
  · exact hz hZero
  have hSite := F.parent_site hParent
  have hAt : NativeAffineParent (fun j ↦ P.center j ∘ C.select)
      (fun j ↦ P.scale j ∘ C.select) P.attachment inner outer :=
    ⟨zParent,hSite.1,hSite.2.2.2.1.comp C.strict.tendsto_atTop,
      hSite.2.2.2.2.comp C.strict.tendsto_atTop⟩
  have hParentRate := (C.ancestor_rate i outer hAt).comp hτ.tendsto_atTop
  have hRawProbe : Tendsto
      (fun n ↦ (x n-P.center inner (C.select (τ n)))/(C.width i.1 (τ n):ℂ))
      atTop (𝓝 (compactBoundaryPhysicalOffset top z)) := by
    have h := ((signed_offset_continuous top).tendsto z).comp hProbe
    simp only [Function.comp_def] at h
    exact h.congr fun n ↦ compact_boundary_physical_offset_involutive top
      ((x n-P.center inner (C.select (τ n)))/(C.width i.1 (τ n):ℂ))
  have hzRaw : compactBoundaryPhysicalOffset top z ≠ 0 := by
    intro heq
    exact hz (compact_boundary_physical_offset_injective top
      (heq.trans (signed_offset_zero top).symm))
  have hRole := (hSources i k).refine hτ
  rw [hk] at hRole
  cases hRole with
  | intrusive _ hPoint hSmall =>
    exact hNearest.nearest_direct_child_probe_excludes_intrusive_lens_point
      hParent (C.strict.comp hτ) (fun n ↦ C.width_pos i.1 (τ n))
      ((C.inner_rate i).comp hτ.tendsto_atTop) hParentRate (points i)
      (fun j _ ↦ (hSources i j).refine hτ) hzRaw hRawProbe hPoint hSmall hClosest

end Geometry

section RetainedCylinder

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable StableExtraction
  Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

/-- Original physical probe values in an occupied internal-disc lens
converge to the actual parent value. The packet, its old-chart sources,
its readout and its selected clock are retained. Maximality supplies
the native compact-test mass, while nearest-child geometry removes
the auxiliary lens exceptions; no filling at those exceptions is
asserted or assumed. -/
theorem cylindrical_actual_packed_disc_nearest_occupied_probe_limit
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {ι : Type} {D' : ι → ContinuationData Ω} {p : ι → R2} {lo hi K' : ι → Set Target}
    {u : ℕ → ContinuationStrip D lower upper i o}
    {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner outer : Fin N) (top : Bool)
    (hEdge : (oldActual.shapes.shape inner).edge = some top)
    (hK : IsCompact (K' (Q.root inner)))
    {gauge : Gauge}
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n)
      Floer.closedStrip (K' (Q.root inner)))
    (hData : SelectedBubbleGraphInput hω (D' (Q.root inner)) gauge u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (closedBall (p (Q.root inner)) 1) (K' (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {V₀ W₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
    {e₀ : Target → V₀} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion Iret 𝓘(ℝ,V₀) ∞ e₀)
    {e : R2 × Target → W₀} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W₀) ∞ e)
    {read : W₀ → V₀} (hReadS : ContDiff ℝ 1 read)
    {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    {j₀ : N₀ → Target} {j₁ : N₁ → Target}
    (hLag₀ : (hω).IsLagrangianEmbedding I₀ j₀) (hLag₁ : (hω).IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ X : R2 × Target, (gauge X).1 = X.1)
    (hHoriz : ∀ q (v : TangentSpace Ig q),
      (SmoothAlmostComplexStructure.pullback gauge
        (continuationPhysicalGraphACS hω (D' (Q.root inner))) q v).1 = (-v.1.2,v.1.1))
    (hVert : ∀ (q : R2 × Target) (v : TangentSpace Iret q.2), v ≠ 0 →
      0 < (Ω).eval₂ q.2 v (SmoothAlmostComplexStructure.pullback gauge
        (continuationPhysicalGraphACS hω (D' (Q.root inner))) q (0,v)).2)
    {Fₑ Hₑ Nₑ : Type}
    [NormedAddCommGroup Fₑ] [NormedSpace ℝ Fₑ] [FiniteDimensional ℝ Fₑ]
    [TopologicalSpace Hₑ] {Iₑ : ModelWithCorners ℝ Fₑ Hₑ} [Iₑ.Boundaryless]
    [TopologicalSpace Nₑ] [ChartedSpace Hₑ Nₑ] [IsManifold Iₑ ∞ Nₑ]
    {jₑ : Nₑ → Target} (hLagₑ : (hω).IsLagrangianEmbedding Iₑ jₑ) (hClosedₑ : IsClosed (range jₑ))
    (hLabelₑ : range jₑ = if top then range j₁ else range j₀)
    (hTraceₑ : ∀ᶠ n in atTop, ∀ z ∈ closedBall (p (Q.root inner)) 1, z.2 = (p (Q.root inner)).2 →
      (gauge.symm (z,selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n z)).2 ∈ range jₑ)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1,
      let w := selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hω (D' (Q.root inner)) gauge (L (LInv (p (Q.root inner))))
      (K' (Q.root inner)) top (if top then range j₁ else range j₀) (if top then hi (Q.root inner) else lo (Q.root inner)))
    (C : CylindricalPackedDiscOrderedFences P inner outer top (p (Q.root inner))
      (a (level (Q.root inner)) ∘ R.select))
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows Forest)
    {zParent : ℂ} (hParent : Forest.parent inner = some (outer,zParent))
    (points : SignedBoundaryNeckMiddleIndex C.m → Fin N → Option ℂ)
    (hSources : ∀ i j, IntermediateLensOldChart (P.center inner ∘ C.select)
      (P.center j ∘ C.select) (C.width i.1) (P.scale j ∘ C.select)
      (P.attachment j) (points i j))
    (hF : ∀ i z, z ∈ C.F i ↔ z = 0 ∨
      ∃ j, points i j = some (compactBoundaryPhysicalOffset top z)) :
    let root := Q.root inner
    let shift := a (level root) ∘ R.select
    let sel := C.select ∘ τ
    let c (n : ℕ) := compactSignedNeckCenter top (p root)
      (P.center inner (sel n)-(shift (sel n):ℂ))
    ∀ (_Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top (p root))
      (selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel)) c
      (fun i ↦ C.width i ∘ τ) (K' root)
      {v | (gauge.symm (p root,v)).2 ∈ range jₑ}
      (P.map outer zParent) (Q.terminal inner).payload.attachmentValue C.F)
      (k : SignedBoundaryNeckMiddleIndex C.m)
      {x : ℕ → ℂ} {z : ℂ}, z ≠ 0 →
      (∀ᶠ n in atTop, x n ∈ complexStrip) →
      Tendsto (fun n ↦ compactBoundaryPhysicalOffset top
        ((x n-P.center inner (sel n))/(C.width k.1 (τ n):ℂ))) atTop (𝓝 z) →
      (∀ j, Forest.parent j = some (outer,zParent) → ∀ᶠ n in atTop,
        dist (x n) (P.center inner (sel n)) ≤ dist (x n) (P.center j (sel n))) →
      Tendsto (fun n ↦ stripMap (u (P.subsequence (sel n))).map (L (x n)))
        atTop (𝓝 (P.map outer zParent)) := by
  dsimp only
  intro Rmark k x z hz hStrip hProbe hClosest
  let root := Q.root inner
  let shift := a (level root) ∘ R.select
  let sel := C.select ∘ τ
  let c (n : ℕ) := compactSignedNeckCenter top (p root)
    (P.center inner (sel n)-(shift (sel n):ℂ))
  let d (n : ℕ) := C.width k.1 (τ n)
  let ξ (n : ℕ) := compactBoundaryPhysicalOffset top
    ((x n-P.center inner (sel n))/(d n:ℂ))
  have hSel : StrictMono sel := C.strict.comp hτ
  have hT := hSel.tendsto_atTop
  have hξ : Tendsto ξ atTop (𝓝 z) := hProbe
  have hZF := C.nearest_direct_child_probe_avoids_occupied_exceptions
    Forest hNearest hParent points hSources hF τ hτ k hz hProbe hClosest
  have hq : (p root).2 = if top then 1 else 0 :=
    (oldActual.shapes.shape inner).literal_edge_root_coordinate
      (oldActual.shapes.anchors.anchor inner) hEdge
  have hc : Tendsto c atTop (𝓝 0) :=
    (compactSignedNeckCenter_tendsto top (oldActual.shapes.anchors.anchor inner).1).comp hT
  have hMass := cylindrical_packed_disc_fixed_clean_mass_of_actual_max gap Q R hMax oldActual
    inner top hEdge hK hConf hData hB he₀ he₀' he he' hReadS hLag₀ hLag₁ hClosed₀ hClosed₁
    hClamp hFirst hLagₑ hClosedₑ hLabelₑ hTraceₑ hRead hTrace hFinish
  have hVoid := (C.clean_tests_and_rings hMass).1
  have hData' : SelectedBubbleGraphInput hω (D' root) gauge u (P.subsequence ∘ sel)
      (shift ∘ sel) (closedBall (p root) 1) (K' root) :=
    ⟨hData.graph_compact,fun n ↦ hData.graph_smooth (sel n),
      fun n ↦ hData.graph_confined (sel n),hT.eventually hData.native,
      hT.eventually hData.graph_equation,hData.tame_neighborhood⟩
  have hUniform := cylindrical_selected_ordered_ghosts_locally_uniform
    u (P.subsequence ∘ sel) (shift ∘ sel) (D' root) gauge hFirst
    hLagₑ hClosedₑ top hq hK (fun n ↦ hConf (sel n)) hData' (hT.eventually hTraceₑ)
    hc (fun n ↦ compactSignedNeckCenter_real top (p root) _)
    (fun i ↦ C.width i ∘ τ) (fun i n ↦ C.width_pos i (τ n))
    (fun i ↦ (C.width_zero i).comp hτ.tendsto_atTop) C.F Rmark
    (fun i T hCompact hClean ↦ (hVoid i T hCompact hClean).comp hτ.tendsto_atTop)
  have hMark := cylindrical_actual_packed_disc_readout_all_marks gap Q R hMax oldActual
    inner outer top hEdge hK hConf hData hB he₀ he₀' he he' hReadS hLag₀ hLag₁ hClosed₀ hClosed₁
    hClamp hFirst hHoriz hVert hLagₑ hClosedₑ hLabelₑ hTraceₑ hRead hTrace hFinish C τ hτ Rmark k.1
  have hξHP : ∀ᶠ n in atTop, ξ n ∈ HP := by
    filter_upwards [hStrip,hT.eventually ((oldActual.shapes.shape inner).literalEdge top hEdge)]
      with n hx hn
    have hxI : (x n).im ∈ Icc (0 : ℝ) 1 := hx
    have hd : 0 < d n := C.width_pos k.1 (τ n)
    change 0 ≤ (compactBoundaryPhysicalOffset top
      ((x n-P.center inner (sel n))/(d n:ℂ))).im
    cases top
    · change 0 ≤ ((x n-P.center inner (sel n))/(d n:ℂ)).im
      rw [Complex.div_ofReal_im,Complex.sub_im,
        show (P.center inner (sel n)).im = 0 from hn,sub_zero]
      exact div_nonneg hxI.1 hd.le
    · change 0 ≤ (-((x n-P.center inner (sel n))/(d n:ℂ))).im
      rw [Complex.neg_im,Complex.div_ofReal_im,Complex.sub_im,
        show (P.center inner (sel n)).im = 1 from hn,← neg_div,neg_sub]
      exact div_nonneg (sub_nonneg.2 hxI.2) hd.le
  have hzHP : z ∈ HP :=
    (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto hξ hξHP
  have hξNot : ∀ᶠ n in atTop, ξ n ∉ (C.F k : Set ℂ) :=
    hξ.eventually ((C.F k).finite_toSet.isClosed.isOpen_compl.mem_nhds hZF)
  have hWithin : Tendsto ξ atTop (𝓝[HP \ (C.F k : Set ℂ)] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hξ,hξHP.and hξNot⟩
  have hLimit := (hUniform k).tendsto_comp continuousWithinAt_const ⟨hzHP,hZF⟩ hWithin
  have hRecover (n : ℕ) :
      planeRescale (P.center inner (sel n)) (d n) (compactBoundaryPhysicalOffset top (ξ n)) = x n := by
    change P.center inner (sel n) + d n •
      compactBoundaryPhysicalOffset top
        (compactBoundaryPhysicalOffset top ((x n-P.center inner (sel n))/(d n:ℂ))) = x n
    rw [compact_boundary_physical_offset_involutive top,Complex.real_smul,
      mul_comm (d n:ℂ),div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (C.width_pos k.1 (τ n)).ne')]
    abel
  have hValue : ∀ᶠ n in atTop,
      selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
        (boundarySourceAffine top (p root) (planeRescale (c n) (d n) (ξ n))) =
      stripMap (u (P.subsequence (sel n))).map (L (x n)) := by
    filter_upwards [hτ.tendsto_atTop.eventually C.projected_center] with n hn
    have hBase : LInv (boundarySourceAffine top (p root) (c n))+
        (shift (sel n):ℂ) = P.center inner (sel n) := hn
    have hBase' : (shift (sel n):ℂ)+LInv (boundarySourceAffine top (p root) (c n)) =
        P.center inner (sel n) := (add_comm _ _).trans hBase
    have hSource := compact_boundary_comparable_signed_source top (p root) (c n) (d n)
      (shift (sel n)) (ξ n)
    rw [hBase',compact_boundary_signed_offset_affine,hRecover n] at hSource
    simpa only [selectedBubbleWindowMap_eq,Function.comp_apply] using
      congrArg (stripMap (u (P.subsequence (sel n))).map) hSource.symm
  rw [hMark] at hLimit
  exact hLimit.congr' hValue

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalPackedDiscOrderedFences.nearest_direct_child_probe_avoids_occupied_exceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalPackedDiscOrderedFences.nearest_direct_child_probe_avoids_occupied_exceptions

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_nearest_occupied_probe_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_nearest_occupied_probe_limit
