module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableSmallerNative
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInterior
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualInterior

/-! Actual clean interior mixed tests: a bounded pass extracts the same terminal with all native jets and is excluded by actual-map maximality. An unbounded pass yields the exact smaller original charge, not yet another chart. -/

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
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000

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
local notation "aff" => StableExtraction.planeRescale

local notation "Punct" => ({0} : Set ℂ)ᶜ

/-- In a native moving interior window where the original actual
comparable graph derivatives are not eventually bounded on an
off-old compact test, there is a smaller original positively charged
probe at a genuine finite off-old site. -/
theorem cylindrical_selected_comparable_interior_unbounded_smaller_probe
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target}
    {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lower upper i o) (σ : ℕ → ℕ) (s : ℕ → ℝ)
    (D' : ContinuationData Ω) (gauge : Gauge) {q : R2} {K : Set Target}
    (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ s n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' gauge u σ s (closedBall q 1) K)
    {c : ℕ → ℂ} {d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q))) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (F : Finset ℂ) (hF0 : (0:ℂ) ∈ F)
    (hInside : ∀ U : Set ℂ, IsCompact U → ∀ᶠ n in atTop,
      MapsTo (aff (c n) (d n)) U SO)
    {A : Set ℂ} (hA : IsCompact A) (hAP : A ⊆ (F : Set ℂ)ᶜ)
    (hBad : ¬∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ A,
      ‖fderiv ℝ (en ∘ (fixedPhysicalGraph (selectedBubbleWindowMap u σ s n) ∘ L)
        ∘ aff (c n) (d n)) z‖ ≤ C) :
    ∃ η > 0, ∃ (τ : ℕ → ℕ) (site : ℂ) (y : ℕ → ℂ) (r : ℕ → ℝ),
      StrictMono τ ∧ site ∉ F ∧ Tendsto y atTop (𝓝 site) ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, η ≤ ∫ z in ball (aff (c (τ n)) (d (τ n)) (y n)) (d (τ n)*r n),
        selectedShiftedBubbleDensity u σ s (τ n) z := by
  classical
  let w := selectedBubbleWindowMap u σ s
  let den := selectedShiftedBubbleDensity u σ s
  let U := openStrip ∩ ball q 1
  let Good (n : ℕ) := ∀ z ∈ SO ∩ L ⁻¹' closedBall q 1,
    LocalContinuationEquation D' (w n) (L z) ∧
      den n z = localContinuationDensity D' (w n) (L z)
  let V (n : ℕ) : Set R2 := if Good n then U else ∅
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_snd).inter isOpen_ball
  have hV (n : ℕ) : IsOpen (V n) := by by_cases h : Good n <;> simp [V,h,hU]
  have hSub (n : ℕ) : V n ⊆ U := by by_cases h : Good n <;> simp [V,h]
  have hUV : U ⊆ Floer.closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz.1
  have hUA : U ⊆ closedBall q 1 := inter_subset_right.trans ball_subset_closedBall
  have hAt (n : ℕ) {z : R2} (hz : z ∈ V n) : Good n ∧ z ∈ U := by
    refine ⟨?_,hSub n hz⟩
    by_contra h
    simp [V,h] at hz
  have hLoc (n : ℕ) {z : ℂ} (hz : L z ∈ V n) :
      LocalContinuationEquation D' (w n) (L z) ∧
        den n z = localContinuationDensity D' (w n) (L z) :=
    (hAt n hz).1 _ ⟨(hAt n hz).2.1,hUA (hAt n hz).2⟩
  have hEq (n : ℕ) (z : R2) (hz : z ∈ V n) : LocalContinuationEquation D' (w n) z := by
    have ht : L (LInv z) ∈ V n := by rwa [Complex.equivRealProdCLM.apply_symm_apply]
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hLoc n ht).1
  have hEx (S : Set ℂ) (hS : IsCompact S) (_hSP : S ⊆ Punct) :
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c n) (d n)) S (V n) := by
    have hN : L ⁻¹' ball q 1 ∈ 𝓝 (LInv q) := by
      apply (isOpen_ball.preimage Complex.equivRealProdCLM.continuous).mem_nhds
      change L (LInv q) ∈ ball q 1
      rw [Complex.equivRealProdCLM.apply_symm_apply]
      exact mem_ball_self one_pos
    filter_upwards [hData.native,hInside S hS,compact_comparable_affine_eventually_maps hN hc hd hd₀ hS]
      with n hG hIn hBall z hz
    have hGood : Good n := hG
    change L (aff (c n) (d n) z) ∈ (if Good n then U else ∅)
    rw [ite_eq_left hGood]
    exact ⟨hIn hz,hBall hz⟩
  have hNonempty : (closedBall q 1 ×ˢ K).Nonempty :=
    ⟨(q,w 0 (0,0)),mem_closedBall_self zero_le_one,
      hConf 0 (show (0,0) ∈ Floer.closedStrip from ⟨le_rfl,zero_le_one⟩)⟩
  have hAP0 : A ⊆ Punct := fun z hz h ↦ (hAP hz) (show z ∈ (F : Set ℂ) from
    (mem_singleton_iff.1 h).symm ▸ hF0)
  obtain ⟨he,hei⟩ := cylindrical_neck_euclidean_embedding (edge := edge)
  obtain ⟨η,hη,τ,z,y,r,hτ,hz,_hy,hY,hr,hr₀,hMass⟩ :=
    exists_native_comparable_smaller_charge_of_unbounded hΩ D' he hei
      (isCompact_closedBall q 1) hK hNonempty hV (fun n ↦ (hSub n).trans hUA)
      (fun n ↦ ((u (σ n)).compactStripShift_smooth (s n)).mono ((hSub n).trans hUV))
      (fun n ↦ (hConf n).mono_left ((hSub n).trans hUV)) hEq hd hd₀ hEx
      (fun n ↦ (selected_shifted_bubble_density_control u σ s n).1)
      (fun n z hz ↦ (hLoc n hz).2) hA hAP0 hBad
  exact ⟨η,hη,τ,z,y,r,hτ,hAP hz,
    hY,hr,hr₀,hMass⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_comparable_interior_unbounded_smaller_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_comparable_interior_unbounded_smaller_probe
