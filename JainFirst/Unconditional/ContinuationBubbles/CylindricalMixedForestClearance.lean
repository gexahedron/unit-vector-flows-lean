module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediaryCore
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling

/-! The interior leg of a mixed neck allows the parent disc to be
nonconstant, retaining its actual filled value at the collapsed site. -/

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

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward


local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Gmove" => (physicalGraphGauge (F := RD) WB forward)
local notation "Gfixed" => (Diffeomorph.refl Ig (R2 × Target) ∞)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "embedNative" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (embedNative : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))

local notation "en" => (cylindricalNeckEuclideanReadback (edge := edge))
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

open StableExtraction

/-- The inner leg of a mixed neck retains the exact shrinking clearance,
not a fictitious fixed-radius interior neighborhood of the edge point.
The nonconstant comparable disc can now supply a genuine outer anchor
and its own filled value at the collapsed sphere site. -/
def CylindricalSelectedClearanceMarkedNeck {D : ContinuationData Ω}
    {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o)
    (σ : ℕ → ℕ) (shift : ℕ → ℝ) (top : Bool) (K' : Set Target) (q : R2) (x : Target) : Prop :=
  let w := selectedBubbleWindowMap u σ shift
  ∃ η > 0, ∃ θ > 0,
    ∀ {z : ℕ → ℂ} {ε d : ℕ → ℝ},
    Tendsto z atTop (𝓝 (LInv q)) → (∀ n, 0 < ε n) → (∀ n, 0 < d n) →
    Tendsto ε atTop (𝓝 0) → Tendsto d atTop (𝓝 0) →
    Tendsto (fun n ↦ ε n / d n) atTop (𝓝 0) →
    (∀ᶠ n in atTop, d n = cylindricalSphereClearance top (z n)) →
    ∀ {α β : ℝ}, 0 < α → β ∈ Ioo 0 (1/2) →
    (∀ᶠ n in atTop, cylindricalSelectedInteriorPaddedMass u σ shift n
      (z n) (ε n) (d n) α β < θ) →
    (∀ᶠ n in atTop, let qn := L (z n + (d n*β : ℝ)); dist (en (qn,w n qn)) (en (q,x)) < η) →
    ∀ {parent child : ℝ → Target} {y : Target},
    MapsTo parent univ K' → MapsTo child univ K' → y ∈ K' →
    Tendsto parent (𝓝[>] 0) (𝓝 x) → Tendsto child atTop (𝓝 y) →
    (∀ t ∈ Ioo 0 (2*β/3),
      Tendsto (fun n ↦ w n (L (z n + (d n*t : ℝ)))) atTop (𝓝 (parent t))) →
    (∀ T ≥ 2*α, Tendsto (fun n ↦ w n (L (z n + (ε n*T : ℝ)))) atTop (𝓝 (child T))) →
    x = y

theorem cylindrical_mixed_marked_interior_neck_of_graph_input
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge) (top : Bool)
    {q : R2} {K' : Set Target} (hK : IsCompact K')
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K')
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K')
    {x : Target} (hx : x ∈ K') : CylindricalSelectedClearanceMarkedNeck u σ shift top K' q x := by
  let w := selectedBubbleWindowMap u σ shift
  let O := SO ∩ L ⁻¹' ball q 1
  let U := L '' O
  have hO : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_im).inter
    (isOpen_ball.preimage Complex.equivRealProdCLM.continuous)
  have hU : IsOpen U := Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ hO
  have hUS : U ⊆ Floer.closedStrip := by
    rintro _ ⟨v,hv,rfl⟩
    exact Ioo_subset_Icc_self hv.1
  have hUA : U ⊆ closedBall q 1 := by
    rintro _ ⟨v,hv,rfl⟩
    exact ball_subset_closedBall hv.2
  obtain ⟨he,heS⟩ := cylindrical_neck_euclidean_embedding (edge := edge)
  obtain ⟨η,hη,θ,hθ,hMatch⟩ := exists_native_interior_neck_attachment hΩ D'
    he heS (isCompact_closedBall q 1) hK (mem_closedBall_self zero_le_one) hx
  refine ⟨η,hη,θ,hθ,?_⟩
  intro z ε d hz hε hd hε₀ hd₀ hRatio hD α β hα hβ hMass hAnchor parent child y
    hPK hCK hy hParent hChild hOut hIn
  refine hMatch hz hε hd hε₀ hd₀ hRatio hα hβ.1 ?_ hAnchor hy
    (fun t ↦ hPK (mem_univ t)) (fun r ↦ hCK (mem_univ r)) hParent hChild hOut hIn
  · filter_upwards [hData.native,hMass,cylindrical_mixed_annulus_eventually_local top q
      (α := fun n ↦ ε n*α/2) hz hd₀ hd hD hβ.2] with n hn hm hTO
    let T := interiorNeckAnnulus (z n) (ε n*α/2) (2*(d n*β))
    have hT : MeasurableSet T := (isCompact_setOf_le_norm_sub_le _ _ _).measurableSet
    have hEq (v : ℂ) (hv : v ∈ T) :
        selectedShiftedBubbleDensity u σ shift n v = localContinuationDensity D' (w n) (L v) :=
      let h := hTO hv
      (hn v ⟨h.1,ball_subset_closedBall h.2⟩).2
    have hInt := (selected_shifted_bubble_density_control u σ shift n).1.integrableOn (s := T)
    refine ⟨U,hU,hUA,(((u (σ n)).compactStripShift_smooth (shift n)).mono hUS).of_le (by simp),
      (hConf n).mono hUS subset_rfl,fun v hv ↦ mem_image_of_mem _ (hTO hv),?_,?_,?_⟩
    · rintro _ ⟨v,hv,rfl⟩
      exact (hn v ⟨hv.1,ball_subset_closedBall hv.2⟩).1
    · exact hInt.congr_fun hEq hT
    · rw [← setIntegral_congr_fun hT hEq]
      exact hm
end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_marked_interior_neck_of_graph_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_marked_interior_neck_of_graph_input
