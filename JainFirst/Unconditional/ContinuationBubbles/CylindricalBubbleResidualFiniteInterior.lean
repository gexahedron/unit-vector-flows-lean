module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualSphere
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableFiniteContinuation

/-! Finite off-intrusion compact original charge on the bounded-gradient
branch supplies one genuine native cylindrical sphere, on the same level. -/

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

/-- The finite-intrusion criterion is evaluated on the literal
selected cylindrical sequence. The true original compact charge must
avoid every previously represented intrusion; untrimmed positivity
does not satisfy that premise. -/
theorem cylindrical_selected_finite_comparable_native_sphere
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (s : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge) {q : R2} {K' lo' hi' : Set Target}
    (hK : IsCompact K')
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ s n) Floer.closedStrip K')
    (hData : SelectedBubbleGraphInput hω D' g u σ s (closedBall q 1) K')
    (F : Finset ℂ) {c : ℕ → ℂ} {d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q))) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hInside : ∀ A : Set ℂ, IsCompact A → A ⊆ (F : Set ℂ)ᶜ →
      ∀ᶠ n in atTop, MapsTo (aff (c n) (d n)) A SO)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (σ n)).energy ≤ B)
    {δ : ℝ} (hδ : 0 < δ) {T : Set ℂ} (hT : IsCompact T) (hTF : T ⊆ (F : Set ℂ)ᶜ)
    (hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in T, (d n)^2 *
      selectedShiftedBubbleDensity u σ s n (aff (c n) (d n) z))
    (hBounds : ∀ A : Set ℂ, IsCompact A → A ⊆ (F : Set ℂ)ᶜ → ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ z ∈ A, ‖fderiv ℝ ((cylindricalNeckEuclideanReadback (edge := edge)) ∘
        (fixedPhysicalGraph (selectedBubbleWindowMap u σ s n) ∘ L) ∘ aff (c n) (d n)) z‖ ≤ C) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ C : NativeTrimmedPayloadChart u (σ ∘ κ) D' q lo' hi' K',
      C.center = (fun n ↦ (s (κ n) : ℂ) + c (κ n)) ∧ C.scale = d ∘ κ ∧ C.domain = univ ∧
      C.exceptional = F ∧ δ ≤ C.terminal.payload.area ∧ C.terminal.payload.area ≤ B ∧
      Nonempty (NativePhysicalChartShape C.center C.scale C.domain) ∧
        NativePhysicalAffineMapReadback u (σ ∘ κ) C.center C.scale C.map C.domain C.exceptional := by
  classical
  let A := closedBall q 1
  let U := openStrip ∩ ball q 1
  let w := selectedBubbleWindowMap u σ s
  let f := selectedShiftedBubbleDensity u σ s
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
  have hEx (S : Set ℂ) (hS : IsCompact S) (hSF : S ⊆ (F : Set ℂ)ᶜ) :
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c n) (d n)) S (V n) := by
    have hO : L ⁻¹' ball q 1 ∈ 𝓝 (LInv q) := by
      apply (isOpen_ball.preimage Complex.equivRealProdCLM.continuous).mem_nhds
      change L (LInv q) ∈ ball q 1
      rw [Complex.equivRealProdCLM.apply_symm_apply]
      exact mem_ball_self one_pos
    filter_upwards [hData.native,hInside S hS hSF,compact_comparable_affine_eventually_maps hO hc hd hd₀ hS]
      with n hG hIn hBall z hz
    have hGood : Good n := hG
    change L (aff (c n) (d n) z) ∈ (if Good n then U else ∅)
    rw [ite_eq_left hGood]
    exact ⟨hIn hz,hBall hz⟩
  have hTot : ∀ᶠ n in atTop, (∫ z,f n z) ≤ B := by
    filter_upwards [hB] with n hn
    simpa only [setIntegral_univ] using ((selected_shifted_bubble_density_control u σ s n).2.2 univ).trans hn
  have he := cylindrical_neck_euclidean_smoothEmbedding (edge := edge)
  have hE' := (embedNative).isSmoothEmbedding_toFun
  obtain ⟨κ,Γ,S,hκ,hΓ,hRead,hNC,hArea,hAreaB,hMark,hKS,_hInt,hVal,hJets,hDensity⟩ :=
    exists_native_finite_comparable_sphere_if_locally_bounded hΩ D' F
      hE'.isEmbedding hE'.isImmersion.contMDiff he.isEmbedding he.isImmersion
      (isCompact_closedBall q 1) hK hV (fun n ↦ (hSub n).trans hUA)
      (fun n ↦ ((u (σ n)).compactStripShift_smooth (s n)).mono ((hSub n).trans hUV))
      (fun n ↦ (hConf n).mono_left ((hSub n).trans hUV)) hEq hd hc hd₀ hEx
      (fun n ↦ (selected_shifted_bubble_density_control u σ s n).1)
      (fun n ↦ (selected_shifted_bubble_density_control u σ s n).2.1)
      (fun n z hz ↦ (hLoc n hz).2) hTot hδ hT hTF hCharge hBounds
  have hDen : TendstoLocallyUniformlyOn (fun n z ↦ (d (κ n))^2 *
      f (κ n) (aff (c (κ n)) (d (κ n)) z)) (boundaryAreaDensity Ω (Prod.snd ∘ Γ) univ)
      atTop (F : Set ℂ)ᶜ := by
    refine hDensity.congr_right fun z hz ↦ ?_
    have hP := F.finite_toSet.isClosed.isOpen_compl
    have hG : (fun q : ℂ ↦ S.val (q : OnePoint ℂ)) =ᶠ[𝓝 z] Prod.snd ∘ Γ :=
      eventually_of_mem (hP.mem_nhds hz) hRead
    let df (f : ℂ → Target) := mfderiv IC Iret f z
    have hD : df (fun q : ℂ ↦ S.val (q : OnePoint ℂ)) = df (Prod.snd ∘ Γ) := hG.mfderiv_eq
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,mfderivWithin_univ]
    change (Ω).eval₂ (S.val (z : OnePoint ℂ)) (df _ (1 : ℂ)) (df _ Complex.I) =
      (Ω).eval₂ ((Prod.snd ∘ Γ) z) (df _ (1 : ℂ)) (df _ Complex.I)
    rw [hRead z hz,hD]; rfl
  obtain ⟨C,hC,hR,hDom,hF,hCmap,_,hEnergy⟩ := cylindrical_comparable_sphere_trimmed_chart u
    (σ ∘ κ) (s ∘ κ) D' (F := F) (K' := K') (L₀ := lo') (L₁ := hi')
    (fun n ↦ hd (κ n)) (fun A hA hAF ↦ hκ.tendsto_atTop.eventually (hInside A hA hAF))
    S hRead hNC (hδ.trans_le hArea) hKS hMark hDen
  have hRawEq : EqOn C.map (Prod.snd ∘ Γ) (F : Set ℂ)ᶜ := by
    intro z hz
    rw [hCmap]
    exact hRead z hz
  obtain ⟨hShape,hActual⟩ := cylindrical_comparable_sphere_actual_shape_and_map C
    hC hR hDom hF hRawEq hΓ
    (by simpa only [selectedBubbleWindowMap,Function.comp_apply] using hVal)
    (fun p k ↦ by simpa only [selectedBubbleWindowMap,Function.comp_apply] using hJets p k)
  exact ⟨κ,hκ,C,hC,hR,hDom,hF,hArea.trans_eq hEnergy.symm,hEnergy.trans_le hAreaB,hShape,hActual⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_finite_comparable_native_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_finite_comparable_native_sphere
