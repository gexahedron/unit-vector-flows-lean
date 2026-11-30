module

public import JainFirst.LagrangianBoundaryChart
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.BoundaryMeanValue
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.RCLike.OperatorNorm
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Transport of the boundary energy estimate

In adapted coordinates, the within-derivative Cauchy–Riemann equation and symplectic area
transport by the same chain rule. On compact chart subsets, tameness compares symplectic area
with the Euclidean integral of the squared real-direction derivative used by the half-disc
mean-value theorem.
-/

public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

namespace JainFirst

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The symplectic form in the local coordinates of a smooth chart. -/
@[expose]
def boundaryChartForm (form : SmoothTwoForm I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) : V → V [⋀^Fin 2]→L[ℝ] ℝ :=
  mpullback 𝓘(ℝ, V) I ψ.symm form.1

/-- Symplectic area density with respect to the standard oriented coordinates on the source. -/
@[expose]
def boundaryAreaDensity (form : SmoothTwoForm I M) (u : ℂ → M) (S : Set ℂ) (z : ℂ) : ℝ :=
  form.eval₂ (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ))
    (mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I)

/-- The closed upper half-plane in the complex source. -/
@[expose]
def boundaryHalfPlane : Set ℂ := {z | 0 ≤ z.im}

/-- Derivatives within the half-plane intersected with an open set are unique. -/
private theorem uniqueDiffOn_boundaryHalfPlane_inter {U : Set ℂ} (hU : IsOpen U) :
    UniqueDiffOn ℝ (boundaryHalfPlane ∩ U) :=
  (uniqueDiffOn_setOfPred_le_im 0).inter hU

/-- The coordinate symplectic form is smooth throughout the chart target. -/
theorem contDiffOn_boundaryChartForm (form : SmoothTwoForm I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) :
    ContDiffOn ℝ ∞ (boundaryChartForm form ψ) ψ.target :=
  form.contDiffOn_mpullback ψ.open_target ψ.symm.contMDiffOn

/-- The coordinate form evaluates on chart derivatives exactly as the ambient form evaluates
on the original tangent vectors. -/
theorem boundaryChartForm_apply_mfderiv (form : SmoothTwoForm I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {x : M} (hx : x ∈ ψ.source)
    (v w : TangentSpace I x) :
    boundaryChartForm form ψ (ψ x) ![mfderiv I 𝓘(ℝ, V) ψ x v, mfderiv I 𝓘(ℝ, V) ψ x w] =
      form.eval₂ x v w := by
  have hleft : (ψ.symm ∘ ψ : M → M) =ᶠ[𝓝 x] id :=
    eventually_of_mem (ψ.open_source.mem_nhds hx) (fun _ hy ↦ ψ.left_inv hy)
  have h : mpullback I 𝓘(ℝ, V) ψ (boundaryChartForm form ψ) x = form.1 x := by
    unfold boundaryChartForm
    rw [← TauCeti.mpullback_comp_at (ψ.mdifferentiableAt (by simp) hx)
      (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hx)), hleft.mpullback_eq, mpullback_id]
  have h' := congrArg (fun α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ ↦ α ![v, w]) h
  have hp := TauCeti.mpullback_apply_pair (I := I) (I' := 𝓘(ℝ, V))
    (ψ : M → V) (F := ℝ) (boundaryChartForm form ψ) x v w
  rw [SmoothBundleForm.eval₂_apply]
  exact hp.symm.trans h'

/-- In a smooth chart, holomorphicity and the symplectic area density transport on any domain
with unique within-derivatives. This applies at the straight edge of a half-disc as well. -/
theorem lagrangianBoundaryChart_transport
    (form : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℂ → M} {S : Set ℂ}
    (hS : UniqueDiffOn ℝ S) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u S)
    (huψ : MapsTo u S ψ.source)
    (hCR : ∀ z ∈ S, mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I =
      J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ))) :
    ContDiffOn ℝ 3 (ψ ∘ u) S ∧ ∀ z ∈ S,
      fderivWithin ℝ (ψ ∘ u) S z Complex.I =
        J.chartPushforward ψ.toOpenPartialHomeomorph (ψ (u z))
          (fderivWithin ℝ (ψ ∘ u) S z 1) ∧
      boundaryAreaDensity form u S z =
        boundaryChartForm form ψ (ψ (u z))
          ![fderivWithin ℝ (ψ ∘ u) S z 1, fderivWithin ℝ (ψ ∘ u) S z Complex.I] := by
  refine ⟨contMDiffOn_iff_contDiffOn.mp
    ((ψ.contMDiffOn.of_le (by simp)).comp hu huψ), fun z hz ↦ ?_⟩
  have hx := huψ hz
  have hdψ := ψ.mdifferentiableAt (by simp) hx
  have hdψs := ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hx)
  have hcomp := mfderivWithin_comp (u := univ) z hdψ.mdifferentiableWithinAt
    (hu.mdifferentiableOn (by norm_num) z hz) (mapsTo_univ _ _) (hS.uniqueMDiffOn z hz)
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hcomp
  have hd (v : ℂ) : fderivWithin ℝ (ψ ∘ u) S z v =
      mfderiv I 𝓘(ℝ, V) ψ (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z v) := by
    have hv := DFunLike.congr_fun hcomp (show TangentSpace 𝓘(ℝ, ℂ) z from v)
    exact hv
  have hJ := (J.toContMDiff ⊤).mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph hx hdψ hdψs
  refine ⟨?_, ?_⟩
  · rw [hd Complex.I, hd 1, hCR z hz]
    change mfderiv I 𝓘(ℝ, V) ψ (u z) (J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ))) = _
    simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
      SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hJ
    exact congrArg
      (fun L : TangentSpace I (u z) →L[ℝ] TangentSpace 𝓘(ℝ, V) (ψ (u z)) ↦
        (L (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ)) : V)) hJ
  · rw [hd 1, hd Complex.I, boundaryChartForm_apply_mfderiv form ψ hx]
    rfl

private theorem continuousOn_applyTwo {X : Type*} [TopologicalSpace X] {S : Set X}
    {σ : X → V [⋀^Fin 2]→L[ℝ] ℝ} {v w : X → V}
    (hσ : ContinuousOn σ S) (hv : ContinuousOn v S) (hw : ContinuousOn w S) :
    ContinuousOn (fun x ↦ σ x ![v x, w x]) S := by
  apply hσ.eval
  apply continuousOn_pi.mpr
  intro j
  fin_cases j
  · exact hv
  · exact hw

private theorem smul_applyTwo (σ : V [⋀^Fin 2]→L[ℝ] ℝ) (a : ℝ) (v w : V) :
    σ ![a • v, a • w] = a ^ 2 * σ ![v, w] := by
  have heq : (![a • v, a • w] : Fin 2 → V) = fun j ↦ a • (![v, w] : Fin 2 → V) j := by
    funext j
    fin_cases j <;> rfl
  rw [heq]
  simpa only [Fin.prod_univ_two, pow_two, smul_eq_mul,
    ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using
    σ.toContinuousMultilinearMap.map_smul_univ (fun _ ↦ a) (![v, w] : Fin 2 → V)

variable [I.Boundaryless] [FiniteDimensional ℝ V]

/-- On a compact chart subset, the conjugated almost complex structure and the coordinate
symplectic form give a quadratic density uniformly comparable to the squared Euclidean norm. -/
theorem exists_boundaryChart_energy_bounds {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {K : Set V}
    (hK : IsCompact K) (hKψ : K ⊆ ψ.target) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ z ∈ K, ∀ v : V,
      a * ‖v‖ ^ 2 ≤
        boundaryChartForm form ψ z ![v, J.chartPushforward ψ.toOpenPartialHomeomorph z v] ∧
      boundaryChartForm form ψ z ![v, J.chartPushforward ψ.toOpenPartialHomeomorph z v] ≤
        b * ‖v‖ ^ 2 := by
  let A := J.chartPushforward ψ.toOpenPartialHomeomorph
  let σ := boundaryChartForm form ψ
  have hpos (z : V) (hz : z ∈ K) (v : V) (hv : v ≠ 0) : 0 < σ z ![v, A z v] := by
    have hzt := hKψ hz
    let x := ψ.symm z
    let w := mfderiv 𝓘(ℝ, V) I ψ.symm z v
    have hx := ψ.map_target hzt
    have hψ := ψ.mdifferentiableAt (by simp) hx
    have hψs := ψ.symm.mdifferentiableAt (by simp) hzt
    have hv' : mfderiv I 𝓘(ℝ, V) ψ x w = v :=
      ψ.toOpenPartialHomeomorph.mfderiv_apply_mfderiv_symm_apply hzt hψ hψs v
    have hw : w ≠ 0 := by
      intro hw
      rw [hw, map_zero] at hv'
      exact hv hv'.symm
    have hz' : ψ x = z := ψ.right_inv hzt
    have hA : A z v = mfderiv I 𝓘(ℝ, V) ψ x (J x w) := by
      change J.chartPushforward ψ.toOpenPartialHomeomorph z v = _
      rw [← J.toContMDiff_chartPushforward ⊤,
        ContMDiffAlmostComplexStructure.chartPushforward_apply,
        SmoothAlmostComplexStructure.toContMDiff_apply]
      rfl
    rw [hA, ← hv', ← hz']
    exact (boundaryChartForm_apply_mfderiv form ψ hx w (J x w)).symm ▸
      (SmoothTwoForm.tames_iff.mp hJ) x w hw
  let D := K ×ˢ sphere (0 : V) 1
  have hD : IsCompact D := hK.prod (isCompact_sphere _ _)
  let q (p : V × V) := σ p.1 ![p.2, A p.1 p.2]
  have hq : ContinuousOn q D := by
    have hσ := (contDiffOn_boundaryChartForm form ψ).continuousOn.comp continuous_fst.continuousOn
      (fun p hp ↦ hKψ hp.1 : MapsTo Prod.fst D ψ.target)
    have hA' : ContDiffOn ℝ ∞ A ψ.target :=
      J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn
    have hA' := hA'.continuousOn.comp continuous_fst.continuousOn
      (fun p hp ↦ hKψ hp.1 : MapsTo Prod.fst D ψ.target)
    exact continuousOn_applyTwo hσ continuous_snd.continuousOn
      (hA'.clm_apply continuous_snd.continuousOn)
  have hbds : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ p ∈ D, a ≤ q p ∧ q p ≤ b := by
    by_cases hne : D.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hD.exists_isMinOn hne hq
      obtain ⟨B, hB⟩ := hD.exists_bound_of_continuousOn hq
      have hp' : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere] using hp.2
      have hp₀ : p.2 ≠ 0 := by
        intro h
        simp [h] at hp'
      exact ⟨q p, |B| + 1, hpos _ hp.1 _ hp₀, by positivity, fun y hy ↦
        ⟨hmin hy, (le_abs_self _).trans ((hB y hy).trans (by linarith [le_abs_self B]))⟩⟩
    · exact ⟨1, 1, one_pos, one_pos, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hbds
  refine ⟨a, b, ha, hb, fun z hz v ↦ ?_⟩
  change a * ‖v‖ ^ 2 ≤ σ z ![v, A z v] ∧ σ z ![v, A z v] ≤ b * ‖v‖ ^ 2
  rcases eq_or_ne v 0 with rfl | hv
  · have hzero : σ z ![0, 0] = 0 :=
      (σ z).map_eq_zero_of_eq _ (by simp) Fin.zero_ne_one
    simp [hzero]
  let w := ‖v‖⁻¹ • v
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hvn.ne']
  have hvw : ‖v‖ • w = v := by simp [w, smul_smul, hvn.ne']
  have hzw : (z, w) ∈ D := ⟨hz, by simp [hw]⟩
  have hscale : σ z ![v, A z v] = ‖v‖ ^ 2 * q (z, w) := by
    conv_lhs => rw [← hvw, map_smul]
    exact smul_applyTwo _ _ _ _
  rw [hscale, mul_comm a, mul_comm b]
  exact ⟨mul_le_mul_of_nonneg_left (hab _ hzw).1 (sq_nonneg _),
    mul_le_mul_of_nonneg_left (hab _ hzw).2 (sq_nonneg _)⟩

/-- Energy comparison and the pinned mean-value estimate in one adapted chart. The half-disc of
radius `r` sits inside a half-disc of radius `R` on which the input map is `C³`. The image of the
smaller open half-disc lies in the specified compact part of the chart. -/
theorem exists_lagrangianBoundaryChart_meanValue {n : ℕ} {L : Set M} {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    (hL : ψ.toOpenPartialHomeomorph.IsImage L (boundaryPlane n))
    (hstd : ∀ z ∈ ψ.target ∩ (boundaryPlane n : Set _),
      J.chartPushforward ψ.toOpenPartialHomeomorph z = boundaryStandardComplex n)
    {K : Set (BoundaryCoordinates n)} (hK : IsCompact K) (hKψ : K ⊆ ψ.target) :
    ∃ a b C δ : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧ 0 < δ ∧
      ∀ ⦃u : ℂ → M⦄ ⦃x₀ z : ℂ⦄ ⦃r R ρ : ℝ⦄, x₀.im = 0 → 0 ≤ z.im → 0 < ρ →
        r < R → ball z ρ ⊆ ball x₀ r →
        ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ ball x₀ R) →
        MapsTo u (boundaryHalfPlane ∩ ball x₀ R) ψ.source →
        (∀ y ∈ boundaryHalfPlane ∩ ball x₀ R,
          mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane y Complex.I =
            J (u y) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane y (1 : ℂ))) →
        (∀ y ∈ ball x₀ r, y.im = 0 → u y ∈ L) →
        MapsTo (ψ ∘ u) (boundaryHalfPlane ∩ ball x₀ r) K →
        let S := boundaryHalfPlane ∩ ball x₀ r
        let e := ∫ y in S, boundaryAreaDensity form u boundaryHalfPlane y
        let q := ∫ y in S, ‖fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane y 1‖ ^ 2
        a * q ≤ e ∧ e ≤ b * q ∧
          (e < δ →
            Real.pi * ρ ^ 2 * ‖fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z 1‖ ^ 2 ≤
              (16 / a) * e ∧
            Real.pi * ρ ^ 2 * ‖fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z‖ ^ 2 ≤ C * e) := by
  let A := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hA : ContDiffOn ℝ ∞ A ψ.target := J.contDiffOn_chartPushforward
    ψ.contMDiffOn ψ.symm.contMDiffOn
  have hAsq (x : BoundaryCoordinates n) (hx : x ∈ K) (v : BoundaryCoordinates n) :
      A x (A x v) = -v := by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
        (hKψ hx) (ψ.mdifferentiableAt (by simp) (ψ.map_target (hKψ hx)))
        (ψ.symm.mdifferentiableAt (by simp) (hKψ hx)) v
  obtain ⟨a, b, ha, hb, henergy⟩ := exists_boundaryChart_energy_bounds hJ ψ hK hKψ
  obtain ⟨d, hd, hmean⟩ :=
    exists_pos_forall_pi_mul_sq_mul_norm_fderivWithin_one_sq_le_sixteen_mul_setIntegral_inter_ball
      ψ.open_target (hA.of_le (by simp)) hK hKψ hAsq
      (boundaryPlane n).isClosed_of_finiteDimensional (fun x hx v hv w hw ↦ by
        change ⟪v, J.chartPushforward ψ.toOpenPartialHomeomorph x w⟫_ℝ = 0
        rw [hstd x ⟨hx.2, hx.1⟩]
        exact inner_boundaryStandardComplex hv hw)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hA.continuousOn.mono hKψ)
  let C := (1 + max M 0) ^ 2 * (16 / a)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨a, b, C, a * d, ha, hb, hC, mul_pos ha hd, ?_⟩
  intro u x₀ z r R ρ hx₀ hz hρ hrR hballs hu huψ hCR huL huK
  let T := boundaryHalfPlane ∩ ball x₀ R
  let B := boundaryHalfPlane ∩ closedBall x₀ r
  let S := boundaryHalfPlane ∩ ball x₀ r
  have hSB : S ⊆ B := inter_subset_inter_right _ ball_subset_closedBall
  have hBT : B ⊆ T := inter_subset_inter_right _ (closedBall_subset_ball hrR)
  have hST := hSB.trans hBT
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const Complex.continuous_im.measurable).inter measurableSet_ball
  have hB : IsCompact B :=
    (isCompact_closedBall x₀ r).of_isClosed_subset
      ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall)
      inter_subset_right
  let g := ψ ∘ u
  let D y := fderivWithin ℝ g boundaryHalfPlane y
  have hm (y : ℂ) (hy : y ∈ T) :
      mfderivWithin 𝓘(ℝ, ℂ) I u T y = mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane y :=
    mfderivWithin_inter (isOpen_ball.mem_nhds hy.2)
  have hf (y : ℂ) (hy : y ∈ T) : fderivWithin ℝ g T y = D y :=
    fderivWithin_inter (isOpen_ball.mem_nhds hy.2)
  have hcrT (y : ℂ) (hy : y ∈ T) :
      mfderivWithin 𝓘(ℝ, ℂ) I u T y Complex.I =
        J (u y) (mfderivWithin 𝓘(ℝ, ℂ) I u T y (1 : ℂ)) := by
    rw [hm y hy]
    exact hCR y hy
  obtain ⟨hg, hgCR⟩ :=
    lagrangianBoundaryChart_transport form J ψ (S := T)
      (uniqueDiffOn_boundaryHalfPlane_inter isOpen_ball) hu huψ hcrT
  have hD : ContinuousOn D T := by
    refine ((hg.fderivWithin (uniqueDiffOn_boundaryHalfPlane_inter isOpen_ball)
      (m := 2) (by norm_num)).continuousOn).congr ?_
    exact fun y hy ↦ (hf y hy).symm
  have hD₁ : ContinuousOn (fun y ↦ D y 1) T := hD.clm_apply continuousOn_const
  have hD₂ : ContinuousOn (fun y ↦ D y Complex.I) T := hD.clm_apply continuousOn_const
  have hσ : ContinuousOn (fun y ↦ boundaryChartForm form ψ (g y)) T :=
    (contDiffOn_boundaryChartForm form ψ).continuousOn.comp hg.continuousOn
      (fun y hy ↦ ψ.map_source (huψ hy))
  have heq (y : ℂ) (hy : y ∈ T) : boundaryAreaDensity form u boundaryHalfPlane y =
      boundaryChartForm form ψ (g y) ![D y 1, D y Complex.I] := by
    have he := (hgCR y hy).2
    rw [boundaryAreaDensity, hm y hy, hf y hy] at he
    exact he
  have hEcont : ContinuousOn (boundaryAreaDensity form u boundaryHalfPlane) T :=
    (continuousOn_applyTwo hσ hD₁ hD₂).congr heq
  have hEint : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane) S :=
    (hEcont.mono hBT).integrableOn_compact hB |>.mono_set hSB
  have hQint : IntegrableOn (fun y ↦ ‖D y 1‖ ^ 2) S :=
    ((hD₁.norm.pow 2).mono hBT).integrableOn_compact hB |>.mono_set hSB
  have hcr (y : ℂ) (hy : y ∈ T) : D y Complex.I = A (g y) (D y 1) := by
    have he := (hgCR y hy).1
    rw [hf y hy] at he
    exact he
  have hcmp (y : ℂ) (hy : y ∈ S) : a * ‖D y 1‖ ^ 2 ≤
      boundaryAreaDensity form u boundaryHalfPlane y ∧
      boundaryAreaDensity form u boundaryHalfPlane y ≤ b * ‖D y 1‖ ^ 2 := by
    rw [heq y (hST hy), hcr y (hST hy)]
    exact henergy _ (huK hy) _
  have hlower : a * (∫ y in S, ‖D y 1‖ ^ 2) ≤
      ∫ y in S, boundaryAreaDensity form u boundaryHalfPlane y := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hQint.const_mul a) hEint hS (fun y hy ↦ (hcmp y hy).1)
  refine ⟨hlower, ?_, fun hsmall ↦ ?_⟩
  · rw [← integral_const_mul]
    exact setIntegral_mono_on hEint (hQint.const_mul b) hS (fun y hy ↦ (hcmp y hy).2)
  have hsmallQ : (∫ y in S, ‖D y 1‖ ^ 2) < d :=
    (lt_of_mul_lt_mul_left (hlower.trans_lt hsmall) ha.le)
  have huplane (y : ℂ) (hy : y ∈ ball x₀ r) (hy₀ : y.im = 0) : g y ∈ boundaryPlane n :=
    (hL (huψ (hST ⟨hy₀.ge, hy⟩))).mpr (huL y hy hy₀)
  have hreal : Real.pi * ρ ^ 2 * ‖D z 1‖ ^ 2 ≤
      (16 / a) * (∫ y in S, boundaryAreaDensity form u boundaryHalfPlane y) := by
    calc
      Real.pi * ρ ^ 2 * ‖D z 1‖ ^ 2 ≤ 16 * (∫ y in S, ‖D y 1‖ ^ 2) :=
        hmean hx₀ hz hρ.le hballs (hg.mono hST) (hD₁.mono hBT)
          (fun y hy ↦ hcr y (hST hy)) huplane huK hsmallQ
      _ ≤ (16 / a) * (∫ y in S, boundaryAreaDensity form u boundaryHalfPlane y) := by
        have h := mul_le_mul_of_nonneg_left hlower (show 0 ≤ 16 / a by positivity)
        convert h using 1
        field_simp
  have hzS : z ∈ S := ⟨hz, hballs (mem_ball_self hρ)⟩
  have hop := (D z).norm_le_of_apply_I_eq (hcr z (hST hzS))
    ((hM _ (huK hzS)).trans (le_max_left M 0)) (le_refl ‖D z 1‖)
  refine ⟨hreal, ?_⟩
  calc
    Real.pi * ρ ^ 2 * ‖D z‖ ^ 2 ≤ Real.pi * ρ ^ 2 * ((1 + max M 0) * ‖D z 1‖) ^ 2 := by
      gcongr
    _ = (1 + max M 0) ^ 2 * (Real.pi * ρ ^ 2 * ‖D z 1‖ ^ 2) := by ring
    _ ≤ C * (∫ y in S, boundaryAreaDensity form u boundaryHalfPlane y) := by
      change _ ≤ ((1 + max M 0) ^ 2 * (16 / a)) * _
      exact (mul_le_mul_of_nonneg_left hreal (sq_nonneg (1 + max M 0))).trans_eq
        (mul_assoc _ _ _).symm

/-- Boundary derivative blow-up in one adapted chart forces a fixed amount of ambient
symplectic area into every sufficiently small half-disc about the boundary limit point. -/
theorem exists_lagrangianBoundaryChart_eventually_area_ge
    {n : ℕ} {L : Set M} {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    (hL : ψ.toOpenPartialHomeomorph.IsImage L (boundaryPlane n))
    (hstd : ∀ z ∈ ψ.target ∩ (boundaryPlane n : Set _),
      J.chartPushforward ψ.toOpenPartialHomeomorph z = boundaryStandardComplex n)
    {K : Set (BoundaryCoordinates n)} (hK : IsCompact K) (hKψ : K ⊆ ψ.target) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℂ → M⦄ ⦃x₀ : ℂ⦄ ⦃R : ℝ⦄,
      x₀.im = 0 →
      (∀ j, ContMDiffOn 𝓘(ℝ, ℂ) I 3 (u j) (boundaryHalfPlane ∩ ball x₀ R)) →
      (∀ j, MapsTo (u j) (boundaryHalfPlane ∩ ball x₀ R) ψ.source) →
      (∀ j, ∀ y ∈ boundaryHalfPlane ∩ ball x₀ R,
        mfderivWithin 𝓘(ℝ, ℂ) I (u j) boundaryHalfPlane y Complex.I =
          J (u j y) (mfderivWithin 𝓘(ℝ, ℂ) I (u j) boundaryHalfPlane y (1 : ℂ))) →
      (∀ j, ∀ y ∈ ball x₀ R, y.im = 0 → u j y ∈ L) →
      (∀ j, MapsTo (ψ ∘ u j) (boundaryHalfPlane ∩ ball x₀ R) K) →
      ∀ ⦃z : ℕ → ℂ⦄, (∀ j, 0 ≤ (z j).im) → Tendsto z atTop (𝓝 x₀) →
        Tendsto (fun j ↦ ‖fderivWithin ℝ (ψ ∘ u j) boundaryHalfPlane (z j)‖) atTop atTop →
        ∀ r, 0 < r → r < R → ∀ᶠ j in atTop,
          δ ≤ ∫ y in boundaryHalfPlane ∩ ball x₀ r,
            boundaryAreaDensity form (u j) boundaryHalfPlane y := by
  obtain ⟨a, b, C, δ, ha, hb, hC, hδ, hmean⟩ :=
    exists_lagrangianBoundaryChart_meanValue hJ ψ hL hstd hK hKψ
  refine ⟨δ, hδ, ?_⟩
  intro u x₀ R hx₀ hu huψ hCR huL huK z hz hzlim hblow r hr hrR
  let ρ := r / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let B := Real.sqrt ((C * δ + 1) / (Real.pi * ρ ^ 2))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB' : Real.pi * ρ ^ 2 * B ^ 2 = C * δ + 1 := by
    dsimp [B]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  filter_upwards [hzlim (isOpen_ball.mem_nhds (mem_ball_self hρ)),
    tendsto_atTop.mp hblow B] with j hj hjB
  have hballs : ball (z j) ρ ⊆ ball x₀ r := by
    intro y hy
    change z j ∈ ball x₀ ρ at hj
    rw [mem_ball] at hj hy ⊢
    dsimp [ρ] at hj hy
    linarith [dist_triangle y (z j) x₀]
  have hrr : ball x₀ r ⊆ ball x₀ R := ball_subset_ball hrR.le
  have hsub : boundaryHalfPlane ∩ ball x₀ r ⊆ boundaryHalfPlane ∩ ball x₀ R :=
    inter_subset_inter_right _ hrr
  by_contra! hjE
  have h := ((hmean hx₀ (hz j) hρ hrR hballs (hu j) (huψ j) (hCR j)
    (fun y hy ↦ huL j y (hrr hy)) ((huK j).mono_left hsub)).2.2 hjE).2
  have hlarge : C * δ + 1 ≤
      Real.pi * ρ ^ 2 * ‖fderivWithin ℝ (ψ ∘ u j) boundaryHalfPlane (z j)‖ ^ 2 := by
    rw [← hB']
    gcongr
  have h' := hlarge.trans_lt (h.trans_lt (mul_lt_mul_of_pos_left hjE hC))
  linarith

end JainFirst
