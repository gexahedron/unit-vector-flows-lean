module

public import JainFirst.LagrangianBoundaryEnergy
import all JainFirst.HolomorphicEnergyGap
import Mathlib.Analysis.Hofer
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Small-energy derivative estimates on a closed strip

Hofer's lemma and a bound on the oscillation select a scale on which the image fits
in one target chart. The interior and adapted boundary mean-value inequalities give
a derivative bound at that scale. Small energy then gives the estimate at the original
scale. Rotation by a half turn exchanges the two boundary lines.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst

/-- The closed unit-width strip in the complex source. -/
@[expose]
def complexUnitStrip : Set ℂ := Complex.im ⁻¹' Icc 0 1

private theorem isClosed_complexUnitStrip : IsClosed complexUnitStrip :=
  isClosed_Icc.preimage Complex.continuous_im

private theorem convex_complexUnitStrip : Convex ℝ complexUnitStrip :=
  (convex_Icc (0 : ℝ) 1).linear_preimage Complex.imCLM.toLinearMap

private theorem uniqueDiffOn_complexUnitStrip : UniqueDiffOn ℝ complexUnitStrip := by
  have hS : complexUnitStrip =
      Complex.equivRealProdCLM ⁻¹' ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩
  rw [hS]
  exact Complex.equivRealProdCLM.uniqueDiffOn_preimage_iff.mpr
    (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one)

private theorem abs_im_sub_le_dist (w z : ℂ) : |w.im - z.im| ≤ dist w z := by
  simpa only [Complex.sub_im, dist_eq_norm] using Complex.abs_im_le_norm (w - z)

private theorem exists_strip_firstExit_scale
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℂ → W} (hf : ContDiffOn ℝ 1 f complexUnitStrip)
    {z : ℂ} (hz : z ∈ complexUnitStrip) {c : ℝ} (hc : 0 < c)
    (hzpos : 0 < ‖fderivWithin ℝ f complexUnitStrip z‖) :
    ∃ y ∈ complexUnitStrip, dist y z ≤ 1 / 8 ∧ ∃ r ∈ Ioc (0 : ℝ) (1 / 16),
      min (‖fderivWithin ℝ f complexUnitStrip z‖ / 16) c ≤
        r * ‖fderivWithin ℝ f complexUnitStrip y‖ ∧
      ∀ w ∈ complexUnitStrip ∩ closedBall y r, dist (f w) (f y) ≤ 2 * c := by
  let S := complexUnitStrip
  let d (w : ℂ) := ‖fderivWithin ℝ f S w‖
  have hd : ContinuousOn d S := (hf.continuousOn_fderivWithin
    uniqueDiffOn_complexUnitStrip le_rfl).norm
  have : CompleteSpace S := isClosed_complexUnitStrip.completeSpace_coe
  obtain ⟨s, hs, y, hs₀, hyz, hprod, hbound⟩ :=
    hofer (X := S) ⟨z, hz⟩ (1 / 16) (by norm_num) hd.domRestrict (fun _ ↦ norm_nonneg _)
  have hprod' : d z / 16 ≤ s * d y := by
    change 1 / 16 * d z ≤ s * d y at hprod
    linarith only [hprod]
  have hy : 0 < d y := by
    by_contra! hn
    exact (div_pos hzpos (by norm_num)).not_ge
      (hprod'.trans (mul_nonpos_of_nonneg_of_nonpos hs.le hn))
  let r := min s (c / d y)
  have hr : 0 < r := lt_min hs (div_pos hc hy)
  have hrs : r ≤ s := min_le_left _ _
  have hrd : r * d y = min (s * d y) c := by
    by_cases h : s ≤ c / d y
    · rw [show r = s from min_eq_left h, min_eq_left ((le_div_iff₀ hy).mp h)]
    · have h' := le_of_not_ge h
      rw [show r = c / d y from min_eq_right h', div_mul_cancel₀ _ hy.ne',
        min_eq_right ((div_le_iff₀ hy).mp h')]
  have hyz' : dist (y : ℂ) z ≤ 1 / 8 := by
    have h : dist (y : ℂ) z ≤ 2 * (1 / 16) := hyz
    linarith
  refine ⟨y, y.2, hyz', r, ⟨hr, hrs.trans hs₀⟩, ?_, ?_⟩
  · exact (min_le_min_right _ hprod').trans_eq hrd.symm
  intro w hw
  let T := S ∩ closedBall (y : ℂ) r
  have hyT : (y : ℂ) ∈ T := ⟨y.2, mem_closedBall_self hr.le⟩
  have hder (v : ℂ) (hv : v ∈ T) : HasFDerivWithinAt f (fderivWithin ℝ f S v) T v :=
    ((hf.differentiableOn_one v hv.1).hasFDerivWithinAt).mono inter_subset_left
  have hbd (v : ℂ) (hv : v ∈ T) : ‖fderivWithin ℝ f S v‖ ≤ 2 * d y :=
    hbound ⟨v, hv.1⟩ (by
      rw [Subtype.dist_eq, dist_comm]
      exact (mem_closedBall.mp hv.2).trans hrs)
  have hconv : Convex ℝ T := convex_complexUnitStrip.inter (convex_closedBall _ _)
  calc
    dist (f w) (f y) = ‖f w - f y‖ := dist_eq_norm _ _
    _ ≤ (2 * d y) * ‖w - (y : ℂ)‖ :=
      hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd hyT hw
    _ ≤ (2 * d y) * r := mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm] using mem_closedBall.mp hw.2) (by positivity)
    _ = 2 * (r * d y) := by ring
    _ ≤ 2 * c := by rw [hrd]; gcongr; exact min_le_right _ _

section Manifold

variable {E H M W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {e : M → W}

local notation "C" => 𝓘(ℝ, ℂ)
local notation "S" => complexUnitStrip
local notation "H₊" => boundaryHalfPlane

private theorem band_mem_nhds {w : ℂ} (h₀ : 0 < w.im) (h₁ : w.im < 1) : S ∈ 𝓝 w :=
  Complex.continuous_im.continuousAt.preimage_mem_nhds (Icc_mem_nhds h₀ h₁)

private theorem band_inter_eq_halfPlane_inter :
    S ∩ {w : ℂ | w.im < 1} = H₊ ∩ {w : ℂ | w.im < 1} := by
  ext w
  change (w.im ∈ Icc 0 1 ∧ w.im < 1) ↔ (0 ≤ w.im ∧ w.im < 1)
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [IsManifold I ∞ M] in
private theorem mfderivWithin_complexUnitStrip_eq_halfPlane {u : ℂ → M} {w : ℂ}
    (hw : w.im < 1) : mfderivWithin C I u S w = mfderivWithin C I u H₊ w := by
  have hn : {w : ℂ | w.im < 1} ∈ 𝓝 w :=
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hw
  rw [← mfderivWithin_inter hn, band_inter_eq_halfPlane_inter, mfderivWithin_inter hn]

private theorem fderivWithin_complexUnitStrip_eq_halfPlane {f : ℂ → W} {w : ℂ}
    (hw : w.im < 1) : fderivWithin ℝ f S w = fderivWithin ℝ f H₊ w := by
  have hn : {w : ℂ | w.im < 1} ∈ 𝓝 w :=
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hw
  rw [← fderivWithin_inter hn, band_inter_eq_halfPlane_inter, fderivWithin_inter hn]

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  {i : N → M} {hω : form.IsNondegenerate}

private theorem exists_strip_lower_derivative_bound (hemb : IsEmbedding e)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' i) :
    ∃ δ > 0, ∃ K > 0, ∀ ⦃u : ℂ → M⦄, ContMDiffOn C I 3 u S →
      (∀ w ∈ S, mfderivWithin C I u S w Complex.I =
        J (u w) (mfderivWithin C I u S w (1 : ℂ))) →
      (∀ w, w.im = 0 → u w ∈ range i) →
      ∀ z ∈ S, z.im ≤ 1 / 2 →
      let Ω := S ∩ closedBall z (1 / 4)
      IntegrableOn (boundaryAreaDensity form u S) Ω →
      (∫ w in Ω, boundaryAreaDensity form u S w) < δ →
      ‖fderivWithin ℝ (e ∘ u) S z‖ ^ 2 ≤ K * ∫ w in Ω, boundaryAreaDensity form u S w := by
  obtain ⟨η₁, hη₁, δ₁, hδ₁, B₁, hB₁, hmean₁⟩ := exists_uniform_interior_estimate hJ hemb he
  obtain ⟨η₂, hη₂, δ₂, hδ₂, B₂, hB₂, hmean₂⟩ := exists_uniform_boundary_estimate hJ hL hemb he
  let c := min η₁ η₂ / 8
  let B := max B₁ B₂
  have hc : 0 < c := div_pos (lt_min hη₁ hη₂) (by norm_num)
  have hB : 0 < B := hB₁.trans_le (le_max_left _ _)
  have hc₁ : 2 * c < η₁ := by dsimp [c]; linarith [min_le_left η₁ η₂]
  have hc₂ : 4 * c < η₂ := by dsimp [c]; linarith [min_le_right η₁ η₂]
  let δ := min (min δ₁ δ₂) ((c / 8) ^ 2 / B)
  refine ⟨δ, lt_min (lt_min hδ₁ hδ₂) (by positivity), 128 ^ 2 * B, by positivity, ?_⟩
  intro u hu hCR huL z hz hz₁ Ω hInt hsmall
  let f := e ∘ u
  let a := boundaryAreaDensity form u S
  let A := ∫ w in Ω, a w
  have hΩ : MeasurableSet Ω := (isClosed_complexUnitStrip.inter isClosed_closedBall).measurableSet
  have ha (w : ℂ) (hw : w ∈ S) : 0 ≤ a w := areaDensity_nonneg hJ (hCR w hw)
  have hA : 0 ≤ A := setIntegral_nonneg hΩ fun w hw ↦ ha w hw.1
  have hmono {T : Set ℂ} (hT : T ⊆ Ω) : ∫ w in T, a w ≤ A :=
    setIntegral_mono_set hInt (ae_restrict_of_forall_mem hΩ (fun w hw ↦ ha w hw.1))
      (Eventually.of_forall hT)
  change A < δ at hsmall
  have hsmall₁ : A < δ₁ := hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsmall₂ : A < δ₂ := hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hf : ContDiffOn ℝ 1 f S :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn
      (hu.of_le (by norm_num)))
  by_cases hzpos : 0 < ‖fderivWithin ℝ f S z‖
  swap
  · have hzero : ‖fderivWithin ℝ f S z‖ = 0 :=
      le_antisymm (le_of_not_gt hzpos) (norm_nonneg _)
    change ‖fderivWithin ℝ f S z‖ ^ 2 ≤ 128 ^ 2 * B * A
    simpa only [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      mul_nonneg (mul_nonneg (sq_nonneg (128 : ℝ)) hB.le) hA
  obtain ⟨y, hy, hyz, r, ⟨hr, hrmax⟩, hscale, hclose⟩ :=
    exists_strip_firstExit_scale hf hz hc hzpos
  have hwin : closedBall y r ⊆ closedBall z (1 / 4) := closedBall_subset_closedBall'
    (by linarith : r + dist y z ≤ 1 / 4)
  have htop (w : ℂ) (hw : w ∈ closedBall y r) : w.im < 1 := by
    have hdist := mem_closedBall.mp (hwin hw)
    linarith [(abs_le.mp ((abs_im_sub_le_dist w z).trans hdist)).2]
  have hmain : (r / 8) ^ 2 * ‖fderivWithin ℝ f S y‖ ^ 2 ≤ B * A := by
    by_cases hy₁ : r / 4 ≤ y.im
    · let R := r / 4
      let ρ := r / 8
      have hρ : 0 < ρ := by dsimp [ρ]; positivity
      have hρR : ρ < R := by dsimp [ρ, R]; linarith
      have hsmallBall : ball y ρ ⊆ ball y R := ball_subset_ball hρR.le
      have hball : ball y R ⊆ closedBall y r :=
        (ball_subset_ball (by dsimp [R]; linarith : R ≤ r)).trans ball_subset_closedBall
      have hpos (w : ℂ) (hw : w ∈ ball y R) : 0 < w.im := by
        have hdist := mem_ball.mp hw
        dsimp [R] at hdist
        linarith [(abs_le.mp (abs_im_sub_le_dist w y)).1]
      have hsub : ball y R ⊆ S := fun w hw ↦
        ⟨(hpos w hw).le, (htop w (hball hw)).le⟩
      have hρΩ : ball y ρ ⊆ Ω := fun w hw ↦
        ⟨hsub (hsmallBall hw), hwin (hball (hsmallBall hw))⟩
      have hnh (w : ℂ) (hw : w ∈ ball y R) : S ∈ 𝓝 w :=
        band_mem_nhds (hpos w hw) (htop w (hball hw))
      have hd (w : ℂ) (hw : w ∈ ball y ρ) : a w = boundaryAreaDensity form u univ w := by
        simp only [a, boundaryAreaDensity, mfderivWithin_univ,
          mfderivWithin_of_mem_nhds (hnh w (hsmallBall hw))]
      have hEq := setIntegral_congr_fun (μ := volume) measurableSet_ball hd
      have hi := (hInt.mono_set hρΩ).congr_fun hd measurableSet_ball
      have hmean := hmean₁ hρ hρR (hu.mono hsub)
        (fun w hw ↦ by
          simpa only [mfderivWithin_of_mem_nhds (hnh w hw)] using hCR w (hsub hw))
        (fun w hw ↦ (hclose w ⟨hsub hw, hball hw⟩).trans_lt hc₁)
        hi (by rw [← hEq]; exact (hmono hρΩ).trans_lt hsmall₁)
      rw [← hEq] at hmean
      rw [fderivWithin_of_mem_nhds (hnh y (mem_ball_self (hρ.trans hρR)))]
      exact hmean.trans (mul_le_mul (le_max_left _ _) (hmono hρΩ)
        (setIntegral_nonneg measurableSet_ball fun w hw ↦ ha w (hρΩ hw).1) hB.le)
    · let x : ℂ := y.re
      let R := 3 * r / 4
      let s := r / 2
      let ρ := r / 4
      have hx : x.im = 0 := Complex.ofReal_im _
      have hy₀ : 0 ≤ y.im := hy.1
      have hxy : dist y x = y.im := by
        have heq : y - x = (y.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [x]
        rw [dist_eq_norm, heq, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hy₀]
      have hxyr : x ∈ closedBall y r := mem_closedBall.mpr (by
        rw [dist_comm, hxy]
        linarith [lt_of_not_ge hy₁])
      have hreg : H₊ ∩ ball x R ⊆ S ∩ closedBall y r := fun w hw ↦ by
        have hwr : w ∈ closedBall y r := mem_closedBall.mpr (by
          have hl := dist_triangle w x y
          rw [dist_comm x y, hxy] at hl
          have hh := mem_ball.mp hw.2
          dsimp [R] at hh
          linarith [lt_of_not_ge hy₁])
        exact ⟨⟨hw.1, (htop w hwr).le⟩, hwr⟩
      have hsR : s < R := by dsimp [s, R]; linarith
      have hsub : H₊ ∩ ball x s ⊆ H₊ ∩ ball x R :=
        inter_subset_inter_right _ (ball_subset_ball hsR.le)
      have hsΩ : H₊ ∩ ball x s ⊆ Ω := fun w hw ↦
        ⟨(hreg (hsub hw)).1, hwin (hreg (hsub hw)).2⟩
      have hballs : ball y ρ ⊆ ball x s := ball_subset_ball' (by
        rw [hxy]
        dsimp [ρ, s]
        linarith [lt_of_not_ge hy₁])
      have hηu : MapsTo u (H₊ ∩ ball x R) (e ⁻¹' ball (e (u x)) η₂) := fun w hw ↦ by
        have hxS : x ∈ S := ⟨hx.ge, hx.le.trans zero_le_one⟩
        change dist (f w) (f x) < η₂
        calc
          dist (f w) (f x) ≤ dist (f w) (f y) + dist (f y) (f x) := dist_triangle _ _ _
          _ ≤ 2 * c + 2 * c :=
            add_le_add (hclose w (hreg hw)) (by rw [dist_comm]; exact hclose x ⟨hxS, hxyr⟩)
          _ < η₂ := by linarith
      have hmeas : MeasurableSet (H₊ ∩ ball x s) :=
        (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter measurableSet_ball
      have hEq : (∫ w in H₊ ∩ ball x s, a w) =
          ∫ w in H₊ ∩ ball x s, boundaryAreaDensity form u H₊ w :=
        setIntegral_congr_fun hmeas fun w hw ↦ by
          simp only [a, boundaryAreaDensity,
            mfderivWithin_complexUnitStrip_eq_halfPlane (htop w (hreg (hsub hw)).2)]
      have hmean := hmean₂ hx hy₀ (by dsimp [ρ]; positivity : 0 < ρ) hsR hballs
        (hu.mono (hreg.trans inter_subset_left))
        (fun w hw ↦ by
          simpa only [mfderivWithin_complexUnitStrip_eq_halfPlane (htop w (hreg hw).2)]
            using hCR w (hreg hw).1)
        huL hηu (by rw [← hEq]; exact (hmono hsΩ).trans_lt hsmall₂)
      rw [← hEq] at hmean
      rw [fderivWithin_complexUnitStrip_eq_halfPlane (htop y (mem_closedBall_self hr.le))]
      calc
        _ ≤ ρ ^ 2 * ‖fderivWithin ℝ f H₊ y‖ ^ 2 := by dsimp [ρ]; gcongr; linarith
        _ ≤ B₂ * ∫ w in H₊ ∩ ball x s, a w := hmean
        _ ≤ B * A := mul_le_mul (le_max_right _ _) (hmono hsΩ)
          (setIntegral_nonneg hmeas fun w hw ↦ ha w (hsΩ hw).1) hB.le
  have hmin : (min (‖fderivWithin ℝ f S z‖ / 16) c / 8) ^ 2 ≤ B * A := by
    calc
      _ ≤ (r * ‖fderivWithin ℝ f S y‖ / 8) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (le_min (by positivity) hc.le) (by norm_num))
          (div_le_div_of_nonneg_right hscale (by norm_num)) 2
      _ = (r / 8) ^ 2 * ‖fderivWithin ℝ f S y‖ ^ 2 := by ring
      _ ≤ B * A := hmain
  have hd : ‖fderivWithin ℝ f S z‖ / 16 ≤ c := by
    by_contra! hlt
    rw [min_eq_right hlt.le] at hmin
    exact (hsmall.trans_le (min_le_right _ _)).not_ge
      ((div_le_iff₀ hB).mpr (by simpa only [mul_comm A B] using hmin))
  rw [min_eq_left hd] at hmin
  change ‖fderivWithin ℝ f S z‖ ^ 2 ≤ 128 ^ 2 * B * A
  nlinarith only [hmin]

private def stripHalfTurn (w : ℂ) : ℂ := Complex.I - w

private theorem stripHalfTurn_involutive : Involutive stripHalfTurn := fun w ↦ by
  simp [stripHalfTurn]

private theorem stripHalfTurn_mem_iff (w : ℂ) :
    stripHalfTurn w ∈ S ↔ w ∈ S := by
  change (Complex.I - w).im ∈ Icc 0 1 ↔ w.im ∈ Icc 0 1
  rw [Complex.sub_im, Complex.I_im]
  constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem stripHalfTurn_isometry : Isometry stripHalfTurn :=
  Isometry.of_dist_eq fun w z ↦ by
    rw [dist_eq_norm, show stripHalfTurn w - stripHalfTurn z = z - w by simp [stripHalfTurn],
      ← dist_eq_norm, dist_comm]

private theorem stripHalfTurn_hasFDerivAt (w : ℂ) :
    HasFDerivAt stripHalfTurn (-ContinuousLinearMap.id ℝ ℂ) w := by
  exact (hasFDerivAt_id (𝕜 := ℝ) w).const_sub Complex.I

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [IsManifold I ∞ M] in
private theorem mfderivWithin_comp_stripHalfTurn {u : ℂ → M}
    (hu : ContMDiffOn C I 3 u S) {w : ℂ} (hw : w ∈ S) (v : ℂ) :
    mfderivWithin C I (u ∘ stripHalfTurn) S w v =
      -mfderivWithin C I u S (stripHalfTurn w) v := by
  have hw' := (stripHalfTurn_mem_iff w).mpr hw
  have huniq := uniqueDiffOn_complexUnitStrip.uniqueMDiffOn w hw
  have hd : HasMFDerivWithinAt C C stripHalfTurn S w (-ContinuousLinearMap.id ℝ ℂ) :=
    (hasMFDerivAt_iff_hasFDerivAt.mpr (stripHalfTurn_hasFDerivAt w)).hasMFDerivWithinAt
  rw [mfderivWithin_comp w (hu.mdifferentiableOn (by norm_num) _ hw')
    hd.mdifferentiableWithinAt (fun z hz ↦ (stripHalfTurn_mem_iff z).mpr hz) huniq,
    hd.mfderivWithin huniq]
  change mfderivWithin C I u S (stripHalfTurn w) (-v) = _
  exact map_neg _ _

private theorem norm_fderivWithin_comp_stripHalfTurn {f : ℂ → W}
    (hf : ContDiffOn ℝ 1 f S) {w : ℂ} (hw : w ∈ S) :
    ‖fderivWithin ℝ (f ∘ stripHalfTurn) S w‖ =
      ‖fderivWithin ℝ f S (stripHalfTurn w)‖ := by
  have hw' := (stripHalfTurn_mem_iff w).mpr hw
  have huniq := uniqueDiffOn_complexUnitStrip w hw
  have hd := (stripHalfTurn_hasFDerivAt w).hasFDerivWithinAt (s := S)
  rw [fderivWithin_comp w (hf.differentiableOn_one _ hw') hd.differentiableWithinAt
    (fun z hz ↦ (stripHalfTurn_mem_iff z).mpr hz) huniq, hd.fderivWithin huniq]
  simp

variable {G H'' N' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ G H''} [I''.Boundaryless]
  [TopologicalSpace N'] [ChartedSpace H'' N'] [IsManifold I'' ∞ N'] [CompactSpace N']
  {i' : N' → M}

/-- For a strip with boundary on two compact Lagrangian embeddings, small symplectic area
on the radius-`1/4` window bounds the squared derivative at its center by a constant
times that area. The estimate holds up to either boundary, with constants independent of
the center and the strip. The derivative is measured through a smooth target embedding. -/
theorem exists_complexStrip_smallEnergy_derivative_bound (hemb : IsEmbedding e)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hJ : form.Tames J)
    (hL₀ : hω.IsLagrangianEmbedding I' i) (hL₁ : hω.IsLagrangianEmbedding I'' i') :
    ∃ δ > 0, ∃ K > 0, ∀ ⦃u : ℂ → M⦄, ContMDiffOn C I 3 u S →
      (∀ w ∈ S, mfderivWithin C I u S w Complex.I =
        J (u w) (mfderivWithin C I u S w (1 : ℂ))) →
      (∀ w, w.im = 0 → u w ∈ range i) → (∀ w, w.im = 1 → u w ∈ range i') →
      ∀ z ∈ S, let Ω := S ∩ closedBall z (1 / 4)
      IntegrableOn (boundaryAreaDensity form u S) Ω →
      (∫ w in Ω, boundaryAreaDensity form u S w) < δ →
      ‖fderivWithin ℝ (e ∘ u) S z‖ ^ 2 ≤ K * ∫ w in Ω, boundaryAreaDensity form u S w := by
  obtain ⟨δ₀, hδ₀, K₀, hK₀, hmean₀⟩ := exists_strip_lower_derivative_bound hemb he hJ hL₀
  obtain ⟨δ₁, hδ₁, K₁, hK₁, hmean₁⟩ := exists_strip_lower_derivative_bound hemb he hJ hL₁
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, max K₀ K₁, hK₀.trans_le (le_max_left _ _), ?_⟩
  intro u hu hCR hu₀ hu₁ z hz Ω hInt hsmall
  have hΩ : MeasurableSet Ω := (isClosed_complexUnitStrip.inter isClosed_closedBall).measurableSet
  have harea : 0 ≤ ∫ w in Ω, boundaryAreaDensity form u S w :=
    setIntegral_nonneg hΩ fun w hw ↦ areaDensity_nonneg hJ (hCR w hw.1)
  by_cases hz₀ : z.im ≤ 1 / 2
  · exact (hmean₀ hu hCR hu₀ z hz hz₀ hInt (hsmall.trans_le (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) harea)
  let v := u ∘ stripHalfTurn
  let z' := stripHalfTurn z
  have hz' : z' ∈ S := (stripHalfTurn_mem_iff z).mpr hz
  have hz'₀ : z'.im ≤ 1 / 2 := by
    change (Complex.I - z).im ≤ _
    rw [Complex.sub_im, Complex.I_im]
    linarith
  have hv : ContMDiffOn C I 3 v S :=
    hu.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
      (fun w hw ↦ (stripHalfTurn_mem_iff w).mpr hw)
  have hvCR (w : ℂ) (hw : w ∈ S) : mfderivWithin C I v S w Complex.I =
      J (v w) (mfderivWithin C I v S w (1 : ℂ)) := by
    simp only [v, mfderivWithin_comp_stripHalfTurn hu hw, Function.comp_apply, map_neg,
      hCR _ ((stripHalfTurn_mem_iff w).mpr hw)]
  have hv₀ (w : ℂ) (hw : w.im = 0) : v w ∈ range i' :=
    hu₁ (stripHalfTurn w) (by simp [stripHalfTurn, hw])
  let Ω' := S ∩ closedBall z' (1 / 4)
  have hpre : stripHalfTurn ⁻¹' Ω = Ω' := by
    ext w
    change (stripHalfTurn w ∈ S ∧ dist (stripHalfTurn w) z ≤ 1 / 4) ↔
      (w ∈ S ∧ dist w z' ≤ 1 / 4)
    rw [stripHalfTurn_mem_iff, ← stripHalfTurn_involutive z,
      stripHalfTurn_isometry.dist_eq]
  have hmeas : MeasurableSet Ω' := hpre ▸ hΩ.preimage stripHalfTurn_isometry.continuous.measurable
  have hmp : MeasurePreserving stripHalfTurn :=
    (volume : Measure ℂ).measurePreserving_sub_left Complex.I
  have hemb' : MeasurableEmbedding stripHalfTurn :=
    stripHalfTurn_isometry.isClosedEmbedding.measurableEmbedding
  have hdens : EqOn (boundaryAreaDensity form v S)
      (boundaryAreaDensity form u S ∘ stripHalfTurn) Ω' := by
    intro w hw
    simp only [v, boundaryAreaDensity, Function.comp_apply,
      mfderivWithin_comp_stripHalfTurn hu hw.1, SmoothBundleForm.eval₂_neg_left,
      SmoothBundleForm.eval₂_neg_right, neg_neg]
  have hInt' : IntegrableOn (boundaryAreaDensity form v S) Ω' := by
    rw [← hpre] at hmeas hdens ⊢
    exact (hmp.integrableOn_comp_preimage hemb').mpr hInt |>.congr_fun hdens.symm hmeas
  have hEq : (∫ w in Ω', boundaryAreaDensity form v S w) =
      ∫ w in Ω, boundaryAreaDensity form u S w := by
    rw [setIntegral_congr_fun hmeas hdens, ← hpre]
    exact hmp.setIntegral_preimage_emb hemb' _ _
  have hbound := hmean₁ hv hvCR hv₀ z' hz' hz'₀ hInt'
    (hEq.trans_lt (hsmall.trans_le (min_le_right _ _)))
  have hf : ContDiffOn ℝ 1 (e ∘ u) S :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn
      (hu.of_le (by norm_num)))
  change ‖fderivWithin ℝ ((e ∘ u) ∘ stripHalfTurn) S z'‖ ^ 2 ≤ _ at hbound
  have hz'z : stripHalfTurn z' = z := stripHalfTurn_involutive z
  rw [norm_fderivWithin_comp_stripHalfTurn hf hz', hz'z, hEq] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) harea)

end Manifold

end JainFirst
