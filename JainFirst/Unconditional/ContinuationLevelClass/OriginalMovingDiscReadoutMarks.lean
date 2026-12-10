module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscChainPaper

/-! Preserve every mark of the same actual signed disc-chain readout.

The original maximal-packing consumer derives its clean-gap mass input
internally. It does not choose another readout or clock, and does not
assert uniform image control on a whole parent junction. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable StableExtraction
  Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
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
local notation "HP" => boundaryHalfPlane

/-- Every mark of this already selected original readout is its outer
mark. The proof uses the readout's own adjacent rays and the same
universally refinable original clean rings; no replacement readout is
selected. -/
theorem cylindrical_selected_boundary_readout_all_marks_of_zero_clean_rings
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ q : R2 × Target, (g q).1 = q.1)
    (hHoriz : ∀ q (v : TangentSpace Ig q),
      (SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D') q v).1 =
        (-v.1.2,v.1.1))
    (hVert : ∀ (q : R2 × Target) (v : TangentSpace Iret q.2), v ≠ 0 →
      0 < (Ω).eval₂ q.2 v
        (SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D') q (0,v)).2)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set Target} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u σ shift n z)).2 ∈ range j)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {m : ℕ} (width : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ k n, 0 < width k n) (hw₀ : ∀ k, Tendsto (width k) atTop (𝓝 0))
    (hRadial : ∀ k l, k < l → RadialBelow (width k) (width l))
    (Z : SignedBoundaryNeckMiddleIndex m → Finset ℂ) {x y : Target}
    (Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top q)
      (selectedBubbleWindowMap u σ shift) c width K
      {v | (g.symm (q,v)).2 ∈ range j} x y Z)
    (hClean : ∀ (k : Fin m) (ψ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono ψ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ width k.castSucc (ψ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/width k.succ (ψ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let W (n : ℕ) := originalNeckProbeFootprint (boundarySourceAffine top q) (shift (ψ (κ n)))
          (planeRescale (c (ψ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop, W n ⊆ Floer.closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in W n, continuationDensity D (u (σ (ψ (κ n)))).map z) atTop (𝓝 0)) :
    ∀ k : Fin (m+1), Rmark.mark k = x := by
  have hEdge (k : Fin m) : Rmark.mark k.castSucc = Rmark.mark k.succ := by
    have h0 : k.succ ≠ 0 := Fin.succ_ne_zero _
    have hNotLast : k.castSucc ≠ Fin.last m := by
      intro heq
      have he := congrArg Fin.val heq
      change k.val = m at he
      omega
    obtain ⟨f,hfK,hfLim,b,hb,hfRay⟩ := Rmark.outer k.succ h0
    obtain ⟨f',hf'K,hf'Lim,a,hf'Ray⟩ := Rmark.inner k.castSucc hNotLast
    symm
    exact cylindrical_mixed_outer_mark_of_original_clean_ring
      u σ shift D' g hFirst hHoriz hVert hLag hClosed top hq hK hConf hData hTrace
      (Rmark.confined k.succ) (Rmark.confined k.castSucc) (Rmark.label k.succ h0)
      hc (hw k.castSucc) (hw k.succ) (hw₀ k.castSucc) (hw₀ k.succ)
      (hRadial k.castSucc k.succ (by change k.val < k.val+1; omega))
      hcR hfK hf'K hfLim hf'Lim hb hfRay hf'Ray (hClean k)
  have hMarks (k : Fin (m+1)) : Rmark.mark k = Rmark.mark 0 := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih => exact (hEdge k).symm.trans ih
  intro k
  exact (hMarks k).trans ((hMarks (Fin.last m)).symm.trans Rmark.last)

/-- For an already chosen same-edge parent-disc fence packet and one
of its strictly refined original readouts, maximality of the unchanged
actual packing supplies every clean-ring premise. All marks of that
same readout equal its actual parent value. The caller retains P, Q,
R, the fence packet, the chosen refinement, and the readout itself. -/
theorem cylindrical_actual_packed_disc_readout_all_marks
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
    ∀ {z : ℂ} (Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top (p root))
      (selectedBubbleWindowMap u (P.subsequence ∘ sel) (shift ∘ sel)) c
      (fun k ↦ C.width k ∘ τ) (K' root)
      {v | (gauge.symm (p root,v)).2 ∈ range jₑ}
      (P.map outer z) (Q.terminal inner).payload.attachmentValue C.F),
      ∀ k : Fin (C.m+1), Rmark.mark k = P.map outer z := by
  dsimp only
  intro z Rmark
  let root := Q.root inner
  let shift := a (level root) ∘ R.select
  let sel := C.select ∘ τ
  have hSel : StrictMono sel := C.strict.comp hτ
  have hT := hSel.tendsto_atTop
  have hq : (p root).2 = if top then 1 else 0 :=
    (oldActual.shapes.shape inner).literal_edge_root_coordinate
      (oldActual.shapes.anchors.anchor inner) hEdge
  have hc : Tendsto (fun n ↦ compactSignedNeckCenter top (p root)
      (P.center inner n-(shift n:ℂ))) atTop (𝓝 0) :=
    compactSignedNeckCenter_tendsto top (oldActual.shapes.anchors.anchor inner).1
  have hMass := cylindrical_packed_disc_fixed_clean_mass_of_actual_max gap Q R hMax oldActual
    inner top hEdge hK hConf hData hB he₀ he₀' he he' hReadS hLag₀ hLag₁ hClosed₀ hClosed₁
    hClamp hFirst hLagₑ hClosedₑ hLabelₑ hTraceₑ hRead hTrace hFinish
  have hGap := (C.clean_tests_and_rings hMass).2
  have hData' : SelectedBubbleGraphInput hω (D' root) gauge u (P.subsequence ∘ sel)
      (shift ∘ sel) (closedBall (p root) 1) (K' root) :=
    ⟨hData.graph_compact,fun n ↦ hData.graph_smooth (sel n),
      fun n ↦ hData.graph_confined (sel n),hT.eventually hData.native,
      hT.eventually hData.graph_equation,hData.tame_neighborhood⟩
  apply cylindrical_selected_boundary_readout_all_marks_of_zero_clean_rings
    u (P.subsequence ∘ sel) (shift ∘ sel) (D' root) gauge hFirst hHoriz hVert
    hLagₑ hClosedₑ top hq hK (fun n ↦ hConf (sel n)) hData' (hT.eventually hTraceₑ)
    (hc.comp hT) (fun n ↦ compactSignedNeckCenter_real top (p root) _)
    (fun k ↦ C.width k ∘ τ) (fun k n ↦ C.width_pos k (τ n))
    (fun k ↦ (C.width_zero k).comp hτ.tendsto_atTop)
    (fun k l hkl ↦ (C.ordered k l hkl).comp hτ.tendsto_atTop) C.F Rmark
  intro k ψ d hψ hd hd₀ hSmall hLarge
  exact hGap k (τ ∘ ψ) d (hτ.comp hψ) hd hd₀ hSmall hLarge

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_readout_all_marks_of_zero_clean_rings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_readout_all_marks_of_zero_clean_rings

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_readout_all_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_readout_all_marks
