module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneMass
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrderedChain
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedInteriorGap

/-! The narrower interior portion of a mixed cylindrical neck:
past the child's true clearance from the physical edge the signed
outer geometry is irrelevant. Inside that clearance all fixed tests
are honest open-strip tests on the same selected moving sequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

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

open StableExtraction

/-- Actual edge clearance cuts out an interior leg from the already
packed sphere to its intermediary mark. The outer ray can come from a
signed chart or a constant intermediary; it is not assumed to be a
packed plane. Actual-map maximality pays all clean tests, including
occupied ghost lenses and every genuinely empty intervening gap. -/
theorem cylindrical_actual_packed_sphere_narrow_interior_chain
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
    (inner : Fin N)
    (top : Bool) {d : ℕ → ℝ} (hd : ∀ᶠ n in atTop,0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top
      (P.center inner n-(a (level (Q.root inner)) (R.select n):ℂ)))
    (hRatio : RadialBelow (fun n ↦ |P.scale inner n|) d)
    (hHierarchy :
      (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,d n/4 ≤ U * |P.scale j n|)
    {x : Target}
    (hRays : NativePackedPlaneInteriorRays
      (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select))
      (fun n ↦ P.center inner n-(a (level (Q.root inner)) (R.select n):ℂ))
      (fun n ↦ |P.scale inner n|) (fun n ↦ d n/4) (K' (Q.root inner))
      x (Q.terminal inner).payload.attachmentValue)
    (hK : IsCompact (K' (Q.root inner)))
    {gauge : Gauge}
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n)
      Floer.closedStrip (K' (Q.root inner)))
    (hData : SelectedBubbleGraphInput hω (D' (Q.root inner)) gauge u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (closedBall (p (Q.root inner)) 1) (K' (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    {V₀ W₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
    {e₀ : Target → V₀} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion Iret 𝓘(ℝ,V₀) ∞ e₀)
    {e : R2 × Target → W₀} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W₀) ∞ e)
    {read : W₀ → V₀} (hReadS : ContDiff ℝ 1 read)
    {F₀ H₀ B₀ F₁ H₁ B₁ : Type}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace B₀] [ChartedSpace H₀ B₀] [IsManifold I₀ ∞ B₀]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace B₁] [ChartedSpace H₁ B₁] [IsManifold I₁ ∞ B₁]
    {j₀ : B₀ → Target} {j₁ : B₁ → Target}
    (hLag₀ : (hω).IsLagrangianEmbedding I₀ j₀) (hLag₁ : (hω).IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph gauge u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1,
      let w := selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hω (D' (Q.root inner)) gauge (L (LInv (p (Q.root inner))))
      (K' (Q.root inner)) top (if top then range j₁ else range j₀) (if top then hi (Q.root inner) else lo (Q.root inner))) :
    ∃ sel : ℕ → ℕ, StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ sel)
        (Q.terminal inner).payload.attachmentValue x) := by
  let s := a (level (Q.root inner)) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n:ℂ)
  let ε (n : ℕ) := |P.scale inner n|
  let ρ (n : ℕ) := d n/4
  have hc : Tendsto c atTop (𝓝 (LInv (p (Q.root inner)))) := (oldActual.shapes.anchors.anchor inner).1
  have hD : ∀ᶠ n in atTop,ball (c n) (d n) ⊆ SO :=
    cylindrical_clearance_ball_eventually_inside top hd₀ hClear
  have hq : p (Q.root inner) ∈ Floer.closedStrip := by
    have hClosed : IsClosed (Complex.im ⁻¹' Icc (0:ℝ) 1) :=
      isClosed_Icc.preimage Complex.continuous_im
    have hx : LInv (p (Q.root inner)) ∈ Complex.im ⁻¹' Icc (0:ℝ) 1 := by
      apply hClosed.mem_of_tendsto hc
      filter_upwards [hd,hD] with n hn hm
      exact Ioo_subset_Icc_self (hm (mem_ball_self hn))
    have hqEq : L (LInv (p (Q.root inner))) = p (Q.root inner) :=
      Complex.equivRealProdCLM.apply_symm_apply _
    rw [← hqEq]
    exact hx
  have hρ : ∀ᶠ n in atTop,0 < ρ n := hd.mono fun _ hn ↦ div_pos hn (by norm_num)
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [zero_div] using hd₀.div_const (4:ℝ)
  have hε₀ : Tendsto ε atTop (𝓝 0) := by
    simpa only [abs_zero] using (oldActual.shapes.anchors.anchor inner).2.abs
  have hSep : RadialBelow ε ρ := by
    have h : Tendsto (fun n ↦ ε n/d n) atTop (𝓝 0) := hRatio
    have hA := h.const_mul (4:ℝ)
    rw [mul_zero] at hA
    refine hA.congr fun n ↦ ?_
    change 4*(ε n/d n) = ε n/(d n/4)
    rw [div_div_eq_mul_div,← mul_div_assoc,mul_comm (4:ℝ) (ε n)]
  have hOpen : ∀ᶠ n in atTop,ball (c n) (ρ n) ⊆ SO := by
    filter_upwards [hd,hD] with n hn hm
    exact (ball_subset_ball (show ρ n ≤ d n from by dsimp [ρ]; linarith)).trans hm
  have hMass := cylindrical_actual_packed_plane_fixed_clean_mass gap Q R hMax oldActual inner
    hK hConf hData hB hq he₀ he₀' he he' hReadS hLag₀ hLag₁ hClosed₀ hClosed₁ hClamp
    hFirst hRead hTrace hFinish
  let hEmb := cylindrical_neck_euclidean_smoothEmbedding (edge := edge)
  exact physical_packed_plane_ordered_chain_of_native_clean_mass hΩ (D' (Q.root inner)) P s inner
    hMass hK hData hConf hEmb.isEmbedding hEmb.isImmersion hc hρ hε₀ hρ₀
    hSep hHierarchy hOpen hRays

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_sphere_narrow_interior_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_sphere_narrow_interior_chain
