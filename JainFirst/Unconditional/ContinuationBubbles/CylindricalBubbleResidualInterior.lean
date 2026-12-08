module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentAnchors
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualUniformBifurcation
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling

/-! Uniform interior mark-or-probe on actual retained cylindrical windows.
All selected maps, charge functions and original indices are literal. -/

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

local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

open StableExtraction

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

local notation "Punct" => ({0} : Set ℂ)ᶜ
local notation "en" => (cylindricalNeckEuclideanReadback (edge := edge))

/-- Euclidean neck observations are used only for compact auxiliary
estimates, not to replace the physical map or physical area. -/
theorem cylindrical_neck_euclidean_smoothEmbedding :
    IsSmoothEmbedding Ig 𝓘(ℝ,CylindricalNeckAmbient edge) ∞ en := by
  let f : (R2 × Y) ≃L[ℝ] CylindricalNeckAmbient edge :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [CylindricalNeckAmbient,finrank_euclideanSpace])
  exact f.toDiffeomorph.isSmoothEmbedding_comp (by simp)
    (retained_cylindrical_bubble_graph_embedding (edge := edge))

/-- This is the actual cylindrical physical sequence. A mismatch
gives a genuine comparable-scale terminal sphere or a smaller charged
probe inside that lens. No claim about whether the latter already
belongs to an old chart is made at this stage. -/
theorem cylindrical_selected_interior_mark_or_bifurcation
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge)
    {q : R2} {K' : Set Target} (hK : IsCompact K')
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K')
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K')
    {x y : Target} (hx : x ∈ K') (hy : y ∈ K')
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0))
    {μ : ℝ} (hμ : 0 < μ) (hOpen : ∀ᶠ n in atTop, ball (c n) (μ * ρ n) ⊆ SO)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (σ n)).energy ≤ B)
    {parent child : ℝ → Target} (hPK : ∀ t, parent t ∈ K') (hCK : ∀ R, child R ∈ K')
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent, Tendsto
      (fun n ↦ selectedBubbleWindowMap u σ shift n (L (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild, Tendsto
      (fun n ↦ selectedBubbleWindowMap u σ shift n (L (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R))) :
    let f := selectedShiftedBubbleDensity u σ shift
    let w := selectedBubbleWindowMap u σ shift
    x = y ∨ ∃ δ > 0, ∃ κ : ℕ → ℕ, ∃ z : ℕ → ℂ,
      StrictMono κ ∧ Tendsto (fun n ↦ L (z n)) atTop (𝓝 q) ∧
      let d (n : ℕ) := ‖z n-c (κ n)‖
      (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ε (κ n)/d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n/ρ (κ n)) atTop (𝓝 0) ∧
      ((∃ δ' > 0, ∃ τ : ℕ → ℕ, ∃ ξ : ℂ, ∃ z' : ℕ → ℂ, ∃ r : ℕ → ℝ,
        StrictMono τ ∧ ξ ≠ 0 ∧ (∀ n, z' n ≠ 0) ∧ Tendsto z' atTop (𝓝 ξ) ∧
        (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ n, δ' ≤ ∫ w' in ball (aff (c (κ (τ n))) (d (τ n)) (z' n)) (d (τ n)*r n),
          f (κ (τ n)) w') ∨
      (∃ (τ : ℕ → ℕ) (Γ : ℂ → R2 × Target) (s : HolomorphicSphere (D'.complexStructure.freezeSmooth q)),
        StrictMono τ ∧ ContMDiffOn IC Ig ∞ Γ Punct ∧
        (∀ z ∈ Punct, s.val (z : OnePoint ℂ) = (Γ z).2) ∧ (∃ z y,s.val z ≠ s.val y) ∧
        δ ≤ s.area Ω ∧ s.area Ω ≤ B ∧
        Tendsto (Prod.snd ∘ Γ) (𝓝[≠] (0:ℂ)) (𝓝 (s.val (0:ℂ))) ∧
        Tendsto (Prod.snd ∘ Γ) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
        (∀ z,s.val z ∈ K') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ en ∘ (fixedPhysicalGraph (w (κ (τ n))) ∘ L) ∘ aff (c (κ (τ n))) (d (τ n)))
          (en ∘ Γ) atTop Punct ∧
        (∀ X k,TendstoLocallyUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ k
            (extChartAt Ig X ∘ (fixedPhysicalGraph (w (κ (τ n))) ∘ L) ∘ aff (c (κ (τ n))) (d (τ n))))
          (iteratedFDeriv ℝ k (extChartAt Ig X ∘ Γ)) atTop (Punct ∩ Γ ⁻¹' (extChartAt Ig X).source)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ (d (τ n))^2*f (κ (τ n)) (aff (c (κ (τ n))) (d (τ n)) z))
          (boundaryAreaDensity Ω (Prod.snd ∘ Γ) univ) atTop Punct)) := by
  classical
  let A := closedBall q 1
  let U := openStrip ∩ ball q 1
  let w := selectedBubbleWindowMap u σ shift
  let f := selectedShiftedBubbleDensity u σ shift
  let Good (n : ℕ) := ∀ z ∈ SO ∩ L ⁻¹' A,
    LocalContinuationEquation D' (w n) (L z) ∧ f n z = localContinuationDensity D' (w n) (L z)
  let V (n : ℕ) : Set R2 := if Good n then U else ∅
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_snd).inter isOpen_ball
  have hUV : U ⊆ Floer.closedStrip := fun z hz ↦ Ioo_subset_Icc_self hz.1
  have hUA : U ⊆ A := inter_subset_right.trans ball_subset_closedBall
  have hV (n : ℕ) : IsOpen (V n) := by
    by_cases h : Good n <;> simp [V,h,hU]
  have hSub (n : ℕ) : V n ⊆ U := by
    by_cases h : Good n <;> simp [V,h]
  have hAt (n : ℕ) {z : R2} (hz : z ∈ V n) : Good n ∧ z ∈ U := by
    refine ⟨?_,hSub n hz⟩
    by_contra h
    simp [V,h] at hz
  have hLoc (n : ℕ) {z : ℂ} (hz : L z ∈ V n) :
      LocalContinuationEquation D' (w n) (L z) ∧ f n z = localContinuationDensity D' (w n) (L z) :=
    (hAt n hz).1 _ ⟨(hAt n hz).2.1,hUA (hAt n hz).2⟩
  have hEq (n : ℕ) (z : R2) (hz : z ∈ V n) : LocalContinuationEquation D' (w n) z := by
    have ht : L (LInv z) ∈ V n := by rwa [Complex.equivRealProdCLM.apply_symm_apply]
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hLoc n ht).1
  have hBall : ∀ᶠ n in atTop, ball (c n) (μ*ρ n) ⊆ L ⁻¹' ball q 1 := by
    have hO : L ⁻¹' ball q 1 ∈ 𝓝 (LInv q) := by
      apply (isOpen_ball.preimage Complex.equivRealProdCLM.continuous).mem_nhds
      change L (LInv q) ∈ ball q 1
      rw [Complex.equivRealProdCLM.apply_symm_apply]
      exact mem_ball_self one_pos
    obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.1 hO
    have hs : Tendsto (fun n ↦ μ*ρ n) atTop (𝓝 0) := by simpa only [mul_zero] using hρ₀.const_mul μ
    filter_upwards [hs.eventually (Iio_mem_nhds (half_pos hr)),hc.eventually (ball_mem_nhds _ (half_pos hr))]
      with n hR₀ hC₀ z hz
    exact hR (mem_ball.2 ((dist_triangle z (c n) (LInv q)).trans_lt
      (by linarith [mem_ball.1 hz,mem_ball.1 hC₀])))
  have hPhys : ∀ᶠ n in atTop, MapsTo L (ball (c n) (μ*ρ n)) (V n) := by
    filter_upwards [hData.native,hOpen,hBall] with n hn ho hb z hz
    have hGood : Good n := hn
    change L z ∈ (if Good n then U else ∅)
    rw [ite_eq_left hGood]
    exact ⟨ho hz,hb hz⟩
  have hTot : ∀ᶠ n in atTop, (∫ z,f n z) ≤ B := by
    filter_upwards [hB] with n hn
    simpa only [setIntegral_univ] using ((selected_shifted_bubble_density_control u σ shift n).2.2 univ).trans hn
  have he := cylindrical_neck_euclidean_smoothEmbedding (edge := edge)
  have hT := (embedNative).isSmoothEmbedding_toFun
  exact exists_native_interior_neck_attachment_or_intermediate_bifurcation
    hΩ D' hT.isEmbedding hT.isImmersion.contMDiff he.isEmbedding he.isImmersion
    (isCompact_closedBall q 1) hK (mem_closedBall_self zero_le_one) hx hy hV
    (fun n ↦ (hSub n).trans hUA)
    (fun n ↦ ((u (σ n)).compactStripShift_smooth (shift n)).mono ((hSub n).trans hUV))
    (fun n ↦ (hConf n).mono_left ((hSub n).trans hUV)) hEq hc hε hρ hε₀ hρ₀ hRatio hμ hPhys
    (fun n ↦ (selected_shifted_bubble_density_control u σ shift n).1)
    (fun n ↦ (selected_shifted_bubble_density_control u σ shift n).2.1)
    (fun n z hz ↦ (hLoc n hz).2) hTot hPK hCK hParent hChild hrParent hOut hIn

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_neck_euclidean_smoothEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_neck_euclidean_smoothEmbedding

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_interior_mark_or_bifurcation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_interior_mark_or_bifurcation
