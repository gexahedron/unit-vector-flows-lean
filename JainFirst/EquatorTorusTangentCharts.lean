module

public import JainFirst.EquatorDiscRegularity
public import JainFirst.TangentDeterminantSection
public import JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.DeterminantSquareSection
import all JainFirst.EquatorTorusHomology
import all Mathlib.Analysis.Complex.Circle
import all Mathlib.Analysis.Complex.Norm
import all Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The actual product-equator tangent planes in hemisphere charts

The differential of the circle-product inclusion has the product of the circle
tangent lines as its image. Reading this differential in any product hemisphere
chart replaces some circle coordinates by their inverses. This gives the
boundary-plane calculation needed for the inserted hemisphere generators.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Reading an actual real tangent image in a complex tangent chart agrees
with differentiating the charted map. -/
theorem map_range_mfderiv_coreChartFrame
    {F M W H N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace F M]
    [IsManifold 𝓘(ℂ, F) 1 M] [IsManifold 𝓘(ℝ, F) 1 M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H]
    {J : ModelWithCorners ℝ W H} [TopologicalSpace N] [ChartedSpace H N]
    {g : N → M} {p : N} (hg : MDifferentiableAt J 𝓘(ℝ, F) g p)
    (a : M) (ha : g p ∈ (chartAt F a).source) :
    ((mfderiv J 𝓘(ℝ, F) g p).toLinearMap.range).map
      (((coreChartFrame (P := TopPair.ofSubset (X := TopCat.of M) (univ : Set M))
          (tangentBundleCore 𝓘(ℂ, F) M) (achart F a) (g p)) : F →ₗ[ℂ] F).restrictScalars ℝ) =
      (mfderiv J 𝓘(ℝ, F) ((extChartAt 𝓘(ℝ, F) a) ∘ g) p).toLinearMap.range := by
  have hd : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) a) (g p) : F →L[ℝ] F) =
      ((bundleCoreCoordEquiv (tangentBundleCore 𝓘(ℂ, F) M)
        (i := achart F (g p)) (j := achart F a) (x := g p)
        (mem_chart_source F (g p)) ha).toContinuousLinearMap.restrictScalars ℝ) := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt ha,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core ha]
    exact tangentCoordChange_restrictScalars ℝ (𝕜' := ℂ) ⟨mem_chart_source F _, ha⟩
  rw [mfderiv_comp p (mdifferentiableAt_extChartAt ha) hg, hd,
    coreChartFrame_of_mem _ ha]
  ext v
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, rfl⟩

private theorem pi_self_model (𝕜 F ι : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] :
    ModelWithCorners.pi (fun _ : ι ↦ 𝓘(𝕜, F)) = 𝓘(𝕜, ι → F) := by
  ext1 <;> simp [ModelWithCorners.pi]

/-- The product circle model used by its ordinary product atlas. -/
abbrev equatorTorusModel (n : ℕ) := ModelWithCorners.pi fun _ : Fin n ↦ 𝓡 1

/-- The coordinatewise inclusion of the product of circles into complex space
has exactly the product of the circle tangent lines as its differential image. -/
theorem range_mfderiv_circlePiVal {n : ℕ} (w : Fin n → Circle) :
    (mfderiv (equatorTorusModel n) 𝓘(ℝ, Fin n → ℂ)
      (fun p : Fin n → Circle ↦ fun i ↦ (p i : ℂ)) w).toLinearMap.range =
      Submodule.pi univ (fun i ↦ equatorTangentLine (w i)) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hcomp (i : Fin n) :
      mfderiv (equatorTorusModel n) 𝓘(ℝ, ℂ) (fun p : Fin n → Circle ↦ (p i : ℂ)) w =
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun c : Circle ↦ (c : ℂ)) (w i)).comp
          (ContinuousLinearMap.proj i) := by
    exact (mfderiv_comp w (hc.mdifferentiable (by simp) _) (mdifferentiable_apply (i := i) _)).trans
      (by rw [TauCeti.mfderiv_apply])
  have hm : MDifferentiableAt (equatorTorusModel n) 𝓘(ℝ, Fin n → ℂ)
      (fun p : Fin n → Circle ↦ fun i ↦ (p i : ℂ)) w :=
    mdifferentiableAt_pi_space.2 fun i ↦
      hc.mdifferentiableAt (by simp) |>.comp w (mdifferentiable_apply (i := i) w)
  have hcomponent (i : Fin n) (u : Fin n → EuclideanSpace ℝ (Fin 1)) :
      (mfderiv (equatorTorusModel n) 𝓘(ℝ, Fin n → ℂ)
        (fun p : Fin n → Circle ↦ fun i ↦ (p i : ℂ)) w u) i =
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun c : Circle ↦ (c : ℂ)) (w i) (u i) := by
    have hp := mfderiv_comp w
      ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℝ] ℂ).contDiff
        (n := 1) |>.contMDiff.mdifferentiableAt one_ne_zero) hm
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hp
    have hv := DFunLike.congr_fun hp u
    change mfderiv (equatorTorusModel n) 𝓘(ℝ, ℂ)
      (fun p : Fin n → Circle ↦ (p i : ℂ)) w u = _ at hv
    rw [hcomp] at hv
    exact hv.symm
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    apply Submodule.mem_pi.2
    intro i _
    rw [← range_mfderiv_circleVal]
    exact ⟨u i, (hcomponent i u).symm⟩
  · intro hv
    have h (i : Fin n) : ∃ u : TangentSpace (𝓡 1) (w i),
        mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun c : Circle ↦ (c : ℂ)) (w i) u = v i := by
      have hi := Submodule.mem_pi.1 hv i (mem_univ i)
      rw [← range_mfderiv_circleVal] at hi
      exact hi
    choose u hu using h
    exact ⟨u, funext fun i ↦ (hcomponent i u).trans (hu i)⟩

/-- The actual tangent image of the circle-product parametrization. -/
def equatorTorusTangentPlane {n : ℕ} (w : Fin n → Circle) : Submodule ℝ (Fin n → ℂ) :=
  (mfderiv (equatorTorusModel n) 𝓘(ℝ, Fin n → ℂ) (equatorTorusInclusion n) w).toLinearMap.range

/-- The product-equator parametrization is smooth in the real manifold models. -/
theorem contMDiff_equatorTorusInclusion (n : ℕ) :
    ContMDiff (equatorTorusModel n) 𝓘(ℝ, Fin n → ℂ) ∞ (equatorTorusInclusion n) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  rw [← pi_self_model ℝ ℂ (Fin n)]
  apply contMDiff_pi_iff.2
  intro i
  have hcoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ ↦ (z : OnePoint ℂ)) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      ((OnePoint.contMDiff_coe (𝕜 := ℂ)).of_le (by simp : (∞ : ℕ∞ω) ≤ ω)).restrictScalars ℝ
  exact hcoe.comp ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_apply)

/-- Switching a hemisphere coordinate inverts that unit-circle coordinate. -/
@[expose] def equatorTorusHemisphereReparam {n : ℕ} (b : Fin n → Bool) :
    (Fin n → Circle) ≃ₘ⟮equatorTorusModel n, equatorTorusModel n⟯ (Fin n → Circle) where
  toFun w i := if b i then (w i)⁻¹ else w i
  invFun w i := if b i then (w i)⁻¹ else w i
  left_inv w := funext fun i ↦ by cases h : b i <;> simp [h]
  right_inv w := funext fun i ↦ by cases h : b i <;> simp [h]
  contMDiff_toFun := contMDiff_pi_iff.2 fun i ↦ by
    change ContMDiff (equatorTorusModel n) (𝓡 1) ∞
      (fun w : Fin n → Circle ↦ if b i then (w i)⁻¹ else w i)
    cases h : b i
    · simpa only [h, Bool.false_eq_true, ↓reduceIte] using
        (contMDiff_apply : ContMDiff (equatorTorusModel n) (𝓡 1) ∞ (fun w : Fin n → Circle ↦ w i))
    · simpa only [h, ↓reduceIte] using
        (contMDiff_apply : ContMDiff (equatorTorusModel n) (𝓡 1) ∞ (fun w : Fin n → Circle ↦ w i)).inv
  contMDiff_invFun := contMDiff_pi_iff.2 fun i ↦ by
    change ContMDiff (equatorTorusModel n) (𝓡 1) ∞
      (fun w : Fin n → Circle ↦ if b i then (w i)⁻¹ else w i)
    cases h : b i
    · simpa only [h, Bool.false_eq_true, ↓reduceIte] using
        (contMDiff_apply : ContMDiff (equatorTorusModel n) (𝓡 1) ∞ (fun w : Fin n → Circle ↦ w i))
    · simpa only [h, ↓reduceIte] using
        (contMDiff_apply : ContMDiff (equatorTorusModel n) (𝓡 1) ∞ (fun w : Fin n → Circle ↦ w i)).inv

@[simp] theorem equatorTorusHemisphereReparam_apply {n : ℕ} (b : Fin n → Bool)
    (w : Fin n → Circle) (i : Fin n) :
    equatorTorusHemisphereReparam b w i = if b i then (w i)⁻¹ else w i := rfl

/-- Every product hemisphere chart contains the entire product equator. -/
theorem equatorTorusInclusion_mem_hemisphereChart {n : ℕ} (b : Fin n → Bool)
    (w : Fin n → Circle) :
    equatorTorusInclusion n w ∈ (chartAt (Fin n → ℂ) (fun i ↦ hemispherePole (b i))).source := by
  change ∀ i ∈ (univ : Set (Fin n)), _
  intro i _
  change ((w i : ℂ) : OnePoint ℂ) ∈ (chartAt ℂ (hemispherePole (b i))).source
  rw [chartAt_hemispherePole, hemisphereChart_source]
  exact fun h ↦ hemispherePole_notMem_equator (!(b i)) (h ▸ ⟨w i, rfl⟩)

/-- The hemisphere chart reads the parametrization by the corresponding
coordinatewise inversion of the circle product. -/
theorem equatorTorusInclusion_hemisphereChart {n : ℕ} (b : Fin n → Bool)
    (w : Fin n → Circle) :
    chartAt (Fin n → ℂ) (fun i ↦ hemispherePole (b i)) (equatorTorusInclusion n w) =
      fun i ↦ (equatorTorusHemisphereReparam b w i : ℂ) := by
  funext i
  change chartAt ℂ (hemispherePole (b i)) ((w i : ℂ) : OnePoint ℂ) = _
  rw [chartAt_hemispherePole]
  rw [equatorTorusHemisphereReparam_apply]
  cases b i <;> simp [hemisphereChart]

/-- The actual tangent image in a product hemisphere chart is the product of
its circle tangent lines. -/
theorem equatorTorusTangentPlane_hemisphereChart {n : ℕ} (b : Fin n → Bool)
    (w : Fin n → Circle) :
    (equatorTorusTangentPlane w).map
      (((coreChartFrame (P := equatorTorusPair n)
        (tangentBundleCore 𝓘(ℂ, Fin n → ℂ) (Fin n → OnePoint ℂ))
        (achart (Fin n → ℂ) (fun i ↦ hemispherePole (b i)))
        (equatorTorusInclusion n w)) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) =
      Submodule.pi univ (fun i ↦ equatorTangentLine (equatorTorusHemisphereReparam b w i)) := by
  have hmap := map_range_mfderiv_coreChartFrame
    ((contMDiff_equatorTorusInclusion n).mdifferentiableAt (by simp) (x := w))
    (fun i ↦ hemispherePole (b i)) (equatorTorusInclusion_mem_hemisphereChart b w)
  change (equatorTorusTangentPlane w).map _ = _ at hmap
  apply hmap.trans
  have he : (extChartAt 𝓘(ℝ, Fin n → ℂ) (fun i ↦ hemispherePole (b i))) ∘
        equatorTorusInclusion n =
      (fun p : Fin n → Circle ↦ fun i ↦ (p i : ℂ)) ∘ equatorTorusHemisphereReparam b := by
    funext p
    exact equatorTorusInclusion_hemisphereChart b p
  rw [he]
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle ↦ (c : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hm : MDifferentiableAt (equatorTorusModel n) 𝓘(ℝ, Fin n → ℂ)
      (fun p : Fin n → Circle ↦ fun i ↦ (p i : ℂ)) (equatorTorusHemisphereReparam b w) :=
    mdifferentiableAt_pi_space.2 fun i ↦
      hc.mdifferentiableAt (by simp) |>.comp _ (mdifferentiable_apply (i := i) _)
  rw [mfderiv_comp w hm ((equatorTorusHemisphereReparam b).mdifferentiable (by simp) _)]
  change (LinearMap.comp _ _).range = _
  rw [LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 ((equatorTorusHemisphereReparam b).isInvertible_mfderiv
      (by simp)).surjective)]
  exact range_mfderiv_circlePiVal _

/-- The same tangent-plane statement in terms of the literal chart coordinates,
so that no choice of circle parametrization appears in its conclusion. -/
theorem equatorTorusTangentPlane_hemisphereChart_of_coordinates {n : ℕ}
    (b : Fin n → Bool) (w c : Fin n → Circle)
    (hc : chartAt (Fin n → ℂ) (fun i ↦ hemispherePole (b i)) (equatorTorusInclusion n w) =
      fun i ↦ (c i : ℂ)) :
    (equatorTorusTangentPlane w).map
      (((coreChartFrame (P := equatorTorusPair n)
        (tangentBundleCore 𝓘(ℂ, Fin n → ℂ) (Fin n → OnePoint ℂ))
        (achart (Fin n → ℂ) (fun i ↦ hemispherePole (b i)))
        (equatorTorusInclusion n w)) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) =
      Submodule.pi univ (fun i ↦ equatorTangentLine (c i)) := by
  have h : equatorTorusHemisphereReparam b w = c := by
    funext i
    apply Circle.ext
    exact congrFun ((equatorTorusInclusion_hemisphereChart b w).symm.trans hc) i
  simpa only [h] using equatorTorusTangentPlane_hemisphereChart b w

end JainFirst
