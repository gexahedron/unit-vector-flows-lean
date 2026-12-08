module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorSphere
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNativeReadout
public import JainFirst.Unconditional.ContinuationBubbles.RescalingWindows
import all JainFirst.StripCompactnessRescaling

/-! A plane limit on the chosen native gauge yields a genuine original
continuation sphere and the original local bound, in that same rescaling. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "TG" => TangentBundle IG (R2 × M)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Reading back a smooth native gauge transports the exact tangent of the
actual rescaling, with no abstract replacement for its physical map. -/
theorem interior_plane_tangent_push
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {w : ℕ → ℂ → R2 × M} {Γ : ℂ → R2 × M} {z : ℂ}
    (hw : ∀ᶠ n in atTop, MDifferentiableAt IC IG (w n) z)
    (hΓ : MDifferentiableAt IC IG Γ z)
    {a : ℂ} (hT : Tendsto (fun n ↦ (⟨w n z,mfderiv IC IG (w n) z a⟩ : TG)) atTop
      (𝓝 (⟨Γ z,mfderiv IC IG Γ z a⟩ : TG))) :
    Tendsto (fun n ↦ (⟨G (w n z),mfderiv IC IG (G ∘ w n) z a⟩ : TG)) atTop
      (𝓝 (⟨G (Γ z),mfderiv IC IG (G ∘ Γ) z a⟩ : TG)) := by
  have h := ((G.contMDiff.continuous_tangentMap (by simp)).tendsto _).comp hT
  have hD (f : ℂ → R2 × M) (hf : MDifferentiableAt IC IG f z) :
      tangentMap IG IG G (⟨f z,mfderiv IC IG f z a⟩ : TG) =
        (⟨G (f z),mfderiv IC IG (G ∘ f) z a⟩ : TG) := by
    change (⟨G (f z),mfderiv IG IG G (f z) (mfderiv IC IG f z a)⟩ : TG) = _
    rw [mfderiv_comp z (G.contMDiff.mdifferentiableAt (by simp)) hf]
    rfl
  rw [hD Γ hΓ] at h
  refine h.congr' ?_
  filter_upwards [hw] with n hn
  exact hD (w n) hn

/-- Finishing an extracted normalized plane with either the identity or
actual moving gauge preserves all native provenance: original strip maps
and source scales, original local real mass, original attaching point and
frozen complex structure. This is the genuine sphere branch even when
the attaching point is on an original strip edge. -/
theorem exists_native_interior_sphere_of_gauged_plane_limit
    (hω : form.IsSymplectic) (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {i : M → Y} (hi : IsEmbedding i) (hiS : ContMDiff I 𝓘(ℝ,Y) ∞ i)
    (u : ℕ → ContinuationStrip D lower upper input output) {K : Set M} (hK : IsCompact K)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} {z₀ : ℂ} (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    {Γ : ℂ → R2 × M} (hΓ : ContMDiff IC IG ∞ Γ)
    (hΓK : ∀ z, (G (Γ z)).2 ∈ K) (hNC : ∃ x y, Γ x ≠ Γ y)
    (hCR : ∀ z, mfderiv IC IG Γ z Complex.I =
      SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hω.2 D)
        (Γ z) (mfderiv IC IG Γ z (1 : ℂ)))
    (hT : ∀ z a, Tendsto (fun n ↦
      let g := (G.symm ∘ continuationPhysicalComplexGraph (u n)) ∘
        StableExtraction.planeRescale (c n) (ε n)
      (⟨g z,mfderiv IC IG g z a⟩ : TG)) atTop
      (𝓝 (⟨Γ z,mfderiv IC IG Γ z a⟩ : TG)))
    {Q : Set R2} (hQ : MeasurableSet Q) (hNear : Q ∈ 𝓝 (L z₀))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ q in Q ∩ openStrip, continuationDensity D (u n).map q) ≤ A) :
    ∃ s : HolomorphicSphere (D.complexStructure.freezeSmooth (L z₀)),
      (∃ x y, s.val x ≠ s.val y) ∧ 0 < s.area form ∧ s.area form ≤ A ∧
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = (G (Γ z)).2) ∧
      Tendsto (fun z ↦ (G (Γ z)).2) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      ∀ x, s.val x ∈ K := by
  let g (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let W (n : ℕ) := (G.symm ∘ continuationPhysicalComplexGraph (u n)) ∘ g n
  let w := G ∘ Γ
  have hw : ContMDiff IC IG ∞ w := G.contMDiff.comp hΓ
  have hOpen (z : ℂ) : ∀ᶠ n in atTop, (g n z).im ∈ Ioo (0 : ℝ) 1 :=
    (eventually_planeAffine_maps_openStrip hε hb ht ‖z‖).mono
      fun _ hn ↦ hn (mem_closedBall_zero_iff.2 le_rfl)
  have hWD (z : ℂ) : ∀ᶠ n in atTop, MDifferentiableAt IC IG (W n) z := by
    filter_upwards [hOpen z] with n hn
    have hn' : g n z ∈ {x : ℂ | x.im ∈ Ioo (0 : ℝ) 1} := hn
    have hO : IsOpen {x : ℂ | x.im ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_im
    have hs := (continuationPhysicalComplexGraph_smooth (u n)).mono
      (fun x (h : x ∈ {x : ℂ | x.im ∈ Ioo (0 : ℝ) 1}) ↦ by
        simpa only [complexStrip,mem_ofPred_eq] using Ioo_subset_Icc_self h)
    have hd : MDifferentiableAt IC IG (continuationPhysicalComplexGraph (u n)) (g n z) :=
      (hs.contMDiffAt (hO.mem_nhds hn')).mdifferentiableAt (by simp)
    exact ((G.symm.contMDiff.mdifferentiableAt (by simp)).comp _ hd).comp z
      ((StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt.restrictScalars
        (𝕜 := ℝ)).mdifferentiableAt
  have hPhysical (n : ℕ) : G ∘ W n = continuationPhysicalComplexGraph (u n) ∘ g n := by
    funext z
    exact G.apply_symm_apply _
  have hT' (z a : ℂ) : Tendsto (fun n ↦
      let v := continuationPhysicalComplexGraph (u n) ∘ g n
      (⟨v z,mfderiv IC IG v z a⟩ : TG)) atTop
      (𝓝 (⟨w z,mfderiv IC IG w z a⟩ : TG)) := by
    refine (interior_plane_tangent_push G (hWD z)
      (hΓ.mdifferentiableAt (by simp)) (hT z a)).congr' ?_
    refine Eventually.of_forall fun n ↦ ?_
    change (⟨(G ∘ W n) z,mfderiv IC IG (G ∘ W n) z a⟩ : TG) = _
    rw [hPhysical]
  have hBase (z : ℂ) : (w z).1 = L z₀ := by
    have hProj : Continuous (fun a : TG ↦ a.1.1) := continuous_fst.comp (FiberBundle.continuous_proj (R2 × E) (TangentSpace IG))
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
    exact ⟨x,y,fun he ↦ h (G.injective he)⟩
  have hInside (z : ℂ) : ∀ᶠ n in atTop, g n z ∈ L ⁻¹' Q :=
    ((Complex.equivRealProdCLM.continuous.tendsto _).comp (tendsto_planeAffine c ε hc hε₀ z)).eventually hNear
  have hMass : ∀ᶠ n in atTop, (∫ z in L ⁻¹' Q, continuationBubbleComplexDensity (u n) z) ≤ A :=
    hA.mono fun n hn ↦ (continuationBubbleComplexDensity_integral (u n) Q).trans_le hn
  exact exists_interior_sphere_of_physical_graph_limit hω D hi hiS hK hw hΓK hBase hNC' hwCR
    (fun n ↦ continuationBubbleComplexDensity_integrable (u n))
    (fun n ↦ continuationBubbleComplexDensity_nonneg (u n))
    (hQ.preimage Complex.equivRealProdCLM.continuous.measurable) hε hInside
    (fun z ↦ native_interior_rescaled_density_tendsto u (hOpen z) (hT' z (1 : ℂ))) hMass

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.interior_plane_tangent_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.interior_plane_tangent_push

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_sphere_of_gauged_plane_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_sphere_of_gauged_plane_limit
