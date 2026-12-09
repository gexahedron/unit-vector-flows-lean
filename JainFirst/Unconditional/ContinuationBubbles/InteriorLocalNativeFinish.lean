module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNativeSphere
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! The native sphere readback needs the fixed equation only on its
retained local window; translated strips need not solve it globally. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "TG" => TangentBundle IG (R2 × M)
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

/-- The same finite-area sphere terminal applies to an exactly
coefficient-autonomous portion of a translated original sequence. The
locally literal equation and original density suffice; no global
`ContinuationStrip` of the frozen datum is assumed. -/
theorem exists_native_interior_sphere_of_local_gauged_plane_limit
    (hω : form.IsSymplectic) (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {i : M → Y} (hi : IsEmbedding i) (hiS : ContMDiff I 𝓘(ℝ,Y) ∞ i)
    (v : ℕ → R2 → M) (hSmooth : ∀ n, ContMDiffOn IR I ∞ (v n) closedStrip)
    {K : Set M} (hK : IsCompact K)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} {z₀ : ℂ} (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hEq : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1, LocalContinuationEquation D (v n) (L z))
    {Γ : ℂ → R2 × M} (hΓ : ContMDiff IC IG ∞ Γ)
    (hΓK : ∀ z, (G (Γ z)).2 ∈ K) (hNC : ∃ x y, Γ x ≠ Γ y)
    (hCR : ∀ z, mfderiv IC IG Γ z Complex.I =
      SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hω.2 D)
        (Γ z) (mfderiv IC IG Γ z (1 : ℂ)))
    (hT : ∀ z a, Tendsto (fun n ↦
      let g := (G.symm ∘ fixedPhysicalGraph (v n) ∘ L) ∘
        StableExtraction.planeRescale (c n) (ε n)
      (⟨g z,mfderiv IC IG g z a⟩ : TG)) atTop
      (𝓝 (⟨Γ z,mfderiv IC IG Γ z a⟩ : TG)))
    (e : ℕ → ℂ → ℝ) (he : ∀ n, Integrable (e n)) (he₀ : ∀ n z, 0 ≤ e n z)
    (hDensity : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1,
      e n z = localContinuationDensity D (v n) (L z))
    {U : Set ℂ} (hU : MeasurableSet U) (hNear : U ∈ 𝓝 z₀)
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ q in U, e n q) ≤ A) :
    ∃ s : HolomorphicSphere (D.complexStructure.freezeSmooth (L z₀)),
      (∃ x y, s.val x ≠ s.val y) ∧ 0 < s.area form ∧ s.area form ≤ A ∧
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = (G (Γ z)).2) ∧
      Tendsto (fun z ↦ (G (Γ z)).2) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      ∀ x, s.val x ∈ K := by
  let g (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let V (n : ℕ) := (fixedPhysicalGraph (v n) ∘ L) ∘ g n
  let W (n : ℕ) := (G.symm ∘ fixedPhysicalGraph (v n) ∘ L) ∘ g n
  let w := G ∘ Γ
  have hw : ContMDiff IC IG ∞ w := G.contMDiff.comp hΓ
  have hOpen (z : ℂ) : ∀ᶠ n in atTop, g n z ∈ OpenC ∩ ball z₀ 1 := by
    filter_upwards [eventually_planeAffine_maps_openStrip hε hb ht ‖z‖,
      (tendsto_planeAffine c ε hc hε₀ z).eventually (ball_mem_nhds _ one_pos)] with n hn hn'
    exact ⟨hn (mem_closedBall_zero_iff.2 le_rfl),hn'⟩
  have hvD (n : ℕ) (z : ℂ) (hz : z ∈ OpenC) : MDifferentiableAt IR I (v n) (L z) := by
    have hz' : L z ∈ openStrip := hz
    exact (((hSmooth n).mono (fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz')).mdifferentiableAt (by simp)
  have hWD (z : ℂ) : ∀ᶠ n in atTop, MDifferentiableAt IC IG (W n) z := by
    filter_upwards [hOpen z] with n hn
    have hd : MDifferentiableAt IC IG (fixedPhysicalGraph (v n) ∘ L) (g n z) :=
      (mdifferentiableAt_id.prodMk (hvD n _ hn.1)).comp _
        ((Complex.equivRealProdCLM.contDiff.contMDiff : ContMDiff IC IR ∞ L).mdifferentiableAt (by simp))
    exact ((G.symm.contMDiff.mdifferentiableAt (by simp)).comp _ hd).comp z
      ((StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt.restrictScalars
        (𝕜 := ℝ)).mdifferentiableAt
  have hPhysical (n : ℕ) : G ∘ W n = V n := by
    funext z
    exact G.apply_symm_apply _
  have hT' (z a : ℂ) : Tendsto (fun n ↦ (⟨V n z,mfderiv IC IG (V n) z a⟩ : TG)) atTop
      (𝓝 (⟨w z,mfderiv IC IG w z a⟩ : TG)) := by
    refine (interior_plane_tangent_push G (hWD z) (hΓ.mdifferentiableAt (by simp)) (hT z a)).congr' ?_
    refine Eventually.of_forall fun n ↦ ?_
    change (⟨(G ∘ W n) z,mfderiv IC IG (G ∘ W n) z a⟩ : TG) = _
    rw [hPhysical]
  have hBase (z : ℂ) : (w z).1 = L z₀ := by
    have hProj : Continuous (fun a : TG ↦ a.1.1) :=
      continuous_fst.comp (FiberBundle.continuous_proj (R2 × E) (TangentSpace IG))
    have h₁ := (hProj.tendsto _).comp (hT' z (1 : ℂ))
    have h₂ := (Complex.equivRealProdCLM.continuous.tendsto _).comp (tendsto_planeAffine c ε hc hε₀ z)
    exact tendsto_nhds_unique h₁ h₂
  have hwCR (z : ℂ) : mfderiv IC IG w z Complex.I =
      continuationPhysicalGraphACS hω.2 D (w z) (mfderiv IC IG w z (1 : ℂ)) := by
    have h := (congrArg (mfderiv IG IG G (Γ z)) (hCR z)).trans
      (SmoothAlmostComplexStructure.mfderiv_pullback_apply G (continuationPhysicalGraphACS hω.2 D)
        (Γ z) (mfderiv IC IG Γ z (1 : ℂ)))
    rw [show mfderiv IC IG w z = (mfderiv IG IG G (Γ z)).comp (mfderiv IC IG Γ z) from
      mfderiv_comp z (G.contMDiff.mdifferentiableAt (by simp)) (hΓ.mdifferentiableAt (by simp))]
    exact h
  have hNC' : ∃ x y, w x ≠ w y := by
    obtain ⟨x,y,h⟩ := hNC
    exact ⟨x,y,fun he' ↦ h (G.injective he')⟩
  have hInside (z : ℂ) : ∀ᶠ n in atTop, g n z ∈ U := (tendsto_planeAffine c ε hc hε₀ z).eventually hNear
  have hEnergy (z : ℂ) : Tendsto (fun n ↦ ε n ^ 2 * e n (g n z)) atTop
      (𝓝 (physicalGraphVerticalDensity D (⟨w z,mfderiv IC IG w z (1 : ℂ)⟩ : TG))) := by
    refine ((continuous_physicalGraphVerticalDensity D).continuousAt.tendsto.comp (hT' z 1)).congr' ?_
    filter_upwards [hOpen z,hEq,hDensity] with n hn hneq hnd
    exact (physicalGraphVerticalDensity_planeRescale (hvD n _ hn.1) (hneq _ hn)).trans
      (congrArg (fun x : ℝ ↦ ε n ^ 2 * x) (hnd _ hn).symm)
  exact exists_interior_sphere_of_physical_graph_limit hω D hi hiS hK hw hΓK hBase hNC' hwCR
    he he₀ hU hε hInside hEnergy hA

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_sphere_of_local_gauged_plane_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_sphere_of_local_gauged_plane_limit
