module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingDiscReadoutMarks
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerProbe
import all JainFirst.StripCompactnessRescaling

/-! Literal original probe values in a vacant internal-disc band.

The actual maximal packing supplies native ring exclusion for the
same ordered packet, and the same retained readout supplies its outer
mark. Fixed-cut whole-annulus control evaluates any original probe
strictly between two adjacent actual widths. No fresh selection,
auxiliary-exception filling or modified-map equation is used. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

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

/-- A strictly intermediate original probe converges to the actual
parent value on the unchanged packet/readout clock. The occupied case
uses nearest-child geometry separately; this vacant case needs only
the two genuine scale ratios and eventual nonzero distance. -/
theorem cylindrical_actual_packed_disc_vacant_probe_limit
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
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    let root := Q.root inner
    let shift := a (level root) ∘ R.select
    let sel := C.select ∘ τ
    let c (n : ℕ) := compactSignedNeckCenter top (p root)
      (P.center inner (sel n)-(shift (sel n):ℂ))
    ∀ {zParent : ℂ} (_Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top (p root))
      (selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel)) c
      (fun i ↦ C.width i ∘ τ) (K' root)
      {v | (gauge.symm (p root,v)).2 ∈ range jₑ}
      (P.map outer zParent) (Q.terminal inner).payload.attachmentValue C.F)
      (k : Fin C.m) {x : ℕ → ℂ},
      (∀ᶠ n in atTop, x n ∈ complexStrip) →
      (∀ᶠ n in atTop, 0 < dist (x n) (P.center inner (sel n))) →
      Tendsto (fun n ↦ C.width k.castSucc (τ n)/dist (x n) (P.center inner (sel n))) atTop (𝓝 0) →
      Tendsto (fun n ↦ dist (x n) (P.center inner (sel n))/C.width k.succ (τ n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ stripMap (u (P.subsequence (sel n))).map (L (x n)))
        atTop (𝓝 (P.map outer zParent)) := by
  dsimp only
  intro zParent Rmark k x hStrip hPos hSmall hLarge
  let root := Q.root inner
  let shift := a (level root) ∘ R.select
  let sel := C.select ∘ τ
  let c (n : ℕ) := compactSignedNeckCenter top (p root)
    (P.center inner (sel n)-(shift (sel n):ℂ))
  let ξ (n : ℕ) := compactBoundaryPhysicalOffset top (x n-P.center inner (sel n))
  let z (n : ℕ) := planeRescale (c n) 1 (ξ n)
  let d (n : ℕ) := dist (x n) (P.center inner (sel n))
  have hSel : StrictMono sel := C.strict.comp hτ
  have hT := hSel.tendsto_atTop
  have hq : (p root).2 = if top then 1 else 0 :=
    (oldActual.shapes.shape inner).literal_edge_root_coordinate
      (oldActual.shapes.anchors.anchor inner) hEdge
  have hc : Tendsto c atTop (𝓝 0) :=
    (compactSignedNeckCenter_tendsto top (oldActual.shapes.anchors.anchor inner).1).comp hT
  have hMass := cylindrical_packed_disc_fixed_clean_mass_of_actual_max gap Q R hMax oldActual
    inner top hEdge hK hConf hData hB he₀ he₀' he he' hReadS hLag₀ hLag₁ hClosed₀ hClosed₁
    hClamp hFirst hLagₑ hClosedₑ hLabelₑ hTraceₑ hRead hTrace hFinish
  have hGap := (C.clean_tests_and_rings hMass).2
  have hData' : SelectedBubbleGraphInput hω (D' root) gauge u (P.subsequence ∘ sel)
      (shift ∘ sel) (closedBall (p root) 1) (K' root) :=
    ⟨hData.graph_compact,fun n ↦ hData.graph_smooth (sel n),
      fun n ↦ hData.graph_confined (sel n),hT.eventually hData.native,
      hT.eventually hData.graph_equation,hData.tame_neighborhood⟩
  have hControl := cylindrical_selected_ordered_vacant_half_annuli_whole_mark
    u (P.subsequence ∘ sel) (shift ∘ sel) (D' root) gauge hFirst
    hLagₑ hClosedₑ top hq hK (fun n ↦ hConf (sel n)) hData' (hT.eventually hTraceₑ)
    hc (fun n ↦ compactSignedNeckCenter_real top (p root) _)
    (fun i ↦ C.width i ∘ τ) (fun i n ↦ C.width_pos i (τ n))
    (fun i ↦ (C.width_zero i).comp hτ.tendsto_atTop)
    (fun i j hij ↦ (C.ordered i j hij).comp hτ.tendsto_atTop) C.F Rmark
    (fun i ψ r hψ hr hr₀ hBelow hAbove ↦
      hGap i (τ ∘ ψ) r (hτ.comp hψ) hr hr₀ hBelow hAbove)
  have hMark := cylindrical_actual_packed_disc_readout_all_marks gap Q R hMax oldActual
    inner outer top hEdge hK hConf hData hB he₀ he₀' he he' hReadS hLag₀ hLag₁ hClosed₀ hClosed₁
    hClamp hFirst hHoriz hVert hLagₑ hClosedₑ hLabelₑ hTraceₑ hRead hTrace hFinish C τ hτ Rmark k.succ
  have hHP : ∀ᶠ n in atTop, z n ∈ HP := by
    filter_upwards [hStrip,hT.eventually ((oldActual.shapes.shape inner).literalEdge top hEdge)]
      with n hx hn
    have hxI : (x n).im ∈ Icc (0 : ℝ) 1 := hx
    have hcR : (c n).im = 0 := compactSignedNeckCenter_real top (p root) _
    cases top
    · change 0 ≤ (c n + 1 • (x n-P.center inner (sel n))).im
      simpa only [one_smul,Complex.add_im,hcR,Complex.sub_im,
        show (P.center inner (sel n)).im = 0 from hn,sub_zero,zero_add] using hxI.1
    · change 0 ≤ (c n + 1 • (-(x n-P.center inner (sel n)))).im
      simp only [one_smul,Complex.add_im,hcR,Complex.neg_im,Complex.sub_im,
        show (P.center inner (sel n)).im = 1 from hn,zero_add]
      linarith [hxI.2]
  have hNorm (n : ℕ) : ‖z n-c n‖ = d n := by
    change ‖(c n+1 • compactBoundaryPhysicalOffset top
      (x n-P.center inner (sel n)))-c n‖ = dist (x n) (P.center inner (sel n))
    rw [add_sub_cancel_left,one_smul]
    cases top
    · change ‖x n - P.center inner (sel n)‖ = dist (x n) (P.center inner (sel n))
      exact (dist_eq_norm _ _).symm
    · change ‖-(x n - P.center inner (sel n))‖ = dist (x n) (P.center inner (sel n))
      rw [norm_neg, dist_eq_norm]
  have hLimit : Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
      (boundarySourceAffine top (p root) (z n))) atTop (𝓝 (P.map outer zParent)) := by
    refine tendsto_def.2 ?_
    intro V hV
    obtain ⟨A,_hA,b₀,hb₀,hImage⟩ := hControl k V (by rwa [hMark])
    let b := b₀/2
    have hb : 0 < b := half_pos hb₀
    have hbb : b < b₀ := half_lt_self hb₀
    have hBelow : ∀ᶠ n in atTop, C.width k.castSucc (τ n)*A ≤ d n := by
      have h0 : Tendsto (fun n ↦ (C.width k.castSucc (τ n)/d n)*A) atTop (𝓝 0) := by
        simpa only [zero_mul] using hSmall.mul_const A
      filter_upwards [hPos,h0.eventually (Iio_mem_nhds zero_lt_one)] with n hn hRate
      rw [show (C.width k.castSucc (τ n)/d n)*A =
        (C.width k.castSucc (τ n)*A)/d n by ring] at hRate
      simpa only [one_mul] using ((div_lt_iff₀ hn).1 hRate).le
    have hAbove : ∀ᶠ n in atTop, d n ≤ C.width k.succ (τ n)*b := by
      filter_upwards [hLarge.eventually (Iio_mem_nhds hb)] with n hn
      simpa only [mul_comm b] using ((div_lt_iff₀ (C.width_pos k.succ (τ n))).1 hn).le
    filter_upwards [hImage A le_rfl b ⟨hb,hbb⟩,hHP,hBelow,hAbove] with n hn hz hLo hHi
    apply hn
    exact ⟨hz,by rwa [hNorm],by rwa [hNorm]⟩
  have hRecover (n : ℕ) :
      planeRescale (P.center inner (sel n)) 1 (compactBoundaryPhysicalOffset top (ξ n)) = x n := by
    change P.center inner (sel n) + 1 •
      compactBoundaryPhysicalOffset top (compactBoundaryPhysicalOffset top
        (x n-P.center inner (sel n))) = x n
    rw [compact_boundary_physical_offset_involutive top,one_smul]
    abel
  have hValue : ∀ᶠ n in atTop,
      selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel) n
        (boundarySourceAffine top (p root) (z n)) =
      stripMap (u (P.subsequence (sel n))).map (L (x n)) := by
    filter_upwards [hτ.tendsto_atTop.eventually C.projected_center] with n hn
    have hBase : LInv (boundarySourceAffine top (p root) (c n))+
        (shift (sel n):ℂ) = P.center inner (sel n) := hn
    have hBase' : (shift (sel n):ℂ)+LInv (boundarySourceAffine top (p root) (c n)) =
        P.center inner (sel n) := (add_comm _ _).trans hBase
    have hSource := compact_boundary_comparable_signed_source top (p root) (c n) 1
      (shift (sel n)) (ξ n)
    rw [hBase',compact_boundary_signed_offset_affine,hRecover n] at hSource
    simpa only [selectedBubbleWindowMap_eq,Function.comp_apply] using
      congrArg (stripMap (u (P.subsequence (sel n))).map) hSource.symm
  exact hLimit.congr' hValue

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_vacant_probe_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_vacant_probe_limit
