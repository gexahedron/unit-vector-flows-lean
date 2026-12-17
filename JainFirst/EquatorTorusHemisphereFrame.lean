module

public import JainFirst.EquatorTorusMaslovGenerators
public import JainFirst.DeterminantSquareFrame
public import JainFirst.DiscSplitMaslov
public import JainFirst.EquatorDiscRegularity
public import JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.EquatorDiscRegularity
import all JainFirst.DiscSplit
import all JainFirst.DeterminantSquareSection
import all JainFirst.EquatorDisc
import all JainFirst.EquatorTorusHomology
import TauCeti.LinearAlgebra.TotallyReal.Maslov.Map

/-!
# Explicit ambient frames for the product hemisphere generators

Each inserted hemisphere lies in a single product hemisphere chart. The
inverse chart transition therefore gives a continuous extending complex frame.
In that frame the boundary tangent loop rotates once in the chosen factor and
is constant in the other factors, so its Maslov index is two.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "D₂" => maslovDiskPair

/-- The actual map of pairs of an inserted hemisphere. -/
def equatorTorusHemisphereMap {n : ℕ} (v : Fin n × Bool) :
    D₂ ⟶ equatorTorusPair n :=
  (EquatorDisc.standard v.2 1).pairMap ≫ equatorTorusFactor 1 v.1

/-- This actual disk represents the previously constructed hemisphere basis class. -/
theorem equatorTorusHemisphereMap_class {n : ℕ} (v : Fin n × Bool) :
    TopPair.singularHomologyMap (equatorTorusHemisphereMap v) Zₘ 2
      complexOrientedDiskClass = hemisphereClass v := by
  rw [equatorTorusHemisphereMap, TopPair.singularHomologyMap_comp]
  rfl

/-- The product pole that specifies an extending chart for one hemisphere. -/
def equatorTorusHemispherePole {n : ℕ} (v : Fin n × Bool) : Fin n → OnePoint ℂ :=
  fun j ↦ hemispherePole (if j = v.1 then v.2 else false)

/-- The actual complex tangent core of the product of Riemann spheres. -/
abbrev equatorTorusComplexTangentCore (n : ℕ) :=
  tangentBundleCore 𝓘(ℂ, Fin n → ℂ) (Fin n → OnePoint ℂ)

/-- A single product hemisphere chart covers the entire inserted disk. -/
theorem equatorTorusHemisphereMap_mem_chart {n : ℕ} (v : Fin n × Bool) (z : (D₂).fst) :
    TopPair.Hom.fst (equatorTorusHemisphereMap v) z ∈
      (equatorTorusComplexTangentCore n).baseSet
        (achart (Fin n → ℂ) (equatorTorusHemispherePole v)) := by
  change (TopPair.Hom.fst (equatorTorusHemisphereMap v) z) ∈
    (chartAt (Fin n → ℂ) (equatorTorusHemispherePole v)).source
  change ∀ j ∈ (univ : Set (Fin n)), _
  intro j _
  change TopPair.Hom.fst (equatorTorusHemisphereMap v) z j ∈
    (chartAt ℂ (equatorTorusHemispherePole v j)).source
  rw [equatorTorusHemisphereMap, TopPair.Hom.fst_comp, TopCat.comp_app,
    equatorTorusFactor_apply]
  by_cases hj : j = v.1
  · simp only [hj, ite_true, equatorTorusHemispherePole, chartAt_hemispherePole]
    change EquatorDisc.standard v.2 1 (diskComplexParameter z) ∈ (hemisphereChart v.2).source
    rw [EquatorDisc.standard_apply]
    exact (hemisphereChart v.2).map_target (by simp)
  · simp only [hj, ite_false, equatorTorusHemispherePole, chartAt_hemispherePole,
      equatorTorusInclusion, ContinuousMap.coe_mk, Pi.one_apply, Circle.coe_one]
    simp [hemisphereChart]

/-- Chart transitions supply a continuous ambient frame over any map whose
image is contained in the chosen bundle chart. -/
def bundleCoreChartFrame {B X F ι : Type} [TopologicalSpace B] [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (C : VectorBundleCore ℂ B F ι) (f : C(X, B)) (i : ι)
    (hi : ∀ x, f x ∈ C.baseSet i) (x : X) : F ≃L[ℂ] F :=
  bundleCoreCoordEquiv C (hi x) (C.mem_baseSet_at (f x))

/-- The chart frame is continuous in the actual bundle topology. -/
theorem continuous_bundleCoreChartFrame {B X F ι : Type}
    [TopologicalSpace B] [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (C : VectorBundleCore ℂ B F ι) (f : C(X, B)) (i : ι)
    (hi : ∀ x, f x ∈ C.baseSet i) :
    Continuous (fun q : X × F ↦ (⟨f q.1, bundleCoreChartFrame C f i hi q.1 q.2⟩ : C.TotalSpace)) := by
  let g : C(X × F, B) := ⟨fun q ↦ f q.1, f.continuous.comp continuous_fst⟩
  exact continuousOn_univ.1 (continuousOn_core_mk_coordChange C g
    continuous_snd.continuousOn (fun q _ ↦ hi q.1))

/-- The inverse chart frame is the existing coordinate reading into the same chart. -/
theorem bundleCoreChartFrame_symm {P : TopPair.{0}} {X F ι : Type} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (C : VectorBundleCore ℂ P.fst F ι) (f : C(X, P.fst)) (i : ι)
    (hi : ∀ x, f x ∈ C.baseSet i) (x : X) :
    (bundleCoreChartFrame C f i hi x).symm.toLinearEquiv =
      coreChartFrame (P := P) C i (f x) := by
  rw [coreChartFrame_of_mem (P := P) C (hi x)]
  rfl

/-- The explicit extending complex frame on an inserted product hemisphere. -/
def equatorTorusHemisphereFrame {n : ℕ} (v : Fin n × Bool) (z : (D₂).fst) :
    (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
  bundleCoreChartFrame (equatorTorusComplexTangentCore n)
    (TopPair.Hom.fst (equatorTorusHemisphereMap v)).hom
    (achart (Fin n → ℂ) (equatorTorusHemispherePole v))
    (equatorTorusHemisphereMap_mem_chart v) z

theorem continuous_equatorTorusHemisphereFrame {n : ℕ} (v : Fin n × Bool) :
    Continuous (fun q : (D₂).fst × (Fin n → ℂ) ↦
      (⟨TopPair.Hom.fst (equatorTorusHemisphereMap v) q.1,
        equatorTorusHemisphereFrame v q.1 q.2⟩ : (equatorTorusComplexTangentCore n).TotalSpace)) :=
  continuous_bundleCoreChartFrame _ _ _ _

/-- The selected product chart reads the standard boundary as one moving circle
coordinate and constant unit coordinates elsewhere. -/
theorem equatorTorusHemisphereMap_chart_boundary {n : ℕ} (v : Fin n × Bool) (t : I) (j : Fin n) :
    chartAt (Fin n → ℂ) (equatorTorusHemispherePole v)
      (TopPair.Hom.fst (equatorTorusHemisphereMap v)
        ((D₂).map (maslovDiskBoundaryPoint t))) j =
      if j = v.1 then (Circle.expLoop t : ℂ) else 1 := by
  change chartAt ℂ (equatorTorusHemispherePole v j)
    (TopPair.Hom.fst (equatorTorusHemisphereMap v) ((D₂).map (maslovDiskBoundaryPoint t)) j) = _
  rw [equatorTorusHemisphereMap, TopPair.Hom.fst_comp, TopCat.comp_app,
    equatorTorusFactor_apply]
  by_cases hj : j = v.1
  · simp only [hj, ite_true, equatorTorusHemispherePole, chartAt_hemispherePole]
    change hemisphereChart v.2 (EquatorDisc.standard v.2 1
      (diskComplexParameter ((D₂).map (maslovDiskBoundaryPoint t)))) = _
    rw [EquatorDisc.standard_apply, hemisphereChart_apply_symm,
      diskComplexParameter_maslovDiskBoundaryPoint, Circle.coe_one, one_mul]
  · simp [hj, equatorTorusHemispherePole, chartAt_hemispherePole,
      equatorTorusInclusion, hemisphereChart]

private def equatorTorusConstantTangentFrame (n : ℕ) : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
  (LinearEquiv.smulOfNeZero ℂ (Fin n → ℂ) Complex.I Complex.I_ne_zero).toContinuousLinearEquiv

/-- The product tangent loop of one explicit hemisphere in its extending chart. -/
def equatorTorusHemisphereTangentLoop {n : ℕ} (i : Fin n) : TotallyRealLoop (Fin n → ℂ) :=
  (DiscSobolev.splitRotatingLoop (DiscSobolev.hemispherePartialIndex i)).map
    (fun _ ↦ equatorTorusConstantTangentFrame n) continuous_const rfl

/-- The local tangent loop makes precisely two half-turns in one coordinate. -/
theorem maslovIndex_equatorTorusHemisphereTangentLoop {n : ℕ} (i : Fin n) :
    (equatorTorusHemisphereTangentLoop i).maslovIndex = 2 := by
  rw [equatorTorusHemisphereTangentLoop, TotallyRealLoop.maslovIndex_map_const,
    DiscSobolev.maslovIndex_splitRotatingLoop, DiscSobolev.sum_hemispherePartialIndex]

/-- The loop consists of the genuine circle tangent lines in the selected
hemisphere chart. -/
theorem equatorTorusHemisphereTangentLoop_apply {n : ℕ} (i : Fin n) (t : I) :
    equatorTorusHemisphereTangentLoop i t =
      Submodule.pi univ (fun j ↦ equatorTangentLine (if j = i then Circle.expLoop t else 1)) := by
  have hline (j : Fin n) :
      DiscSobolev.rotatingLine (DiscSobolev.hemispherePartialIndex i j) (Circle.expLoop t) =
        ℝ ∙ ((if j = i then Circle.expLoop t else 1 : Circle) : ℂ) := by
    by_cases hj : j = i
    · simp [DiscSobolev.hemispherePartialIndex, hj, DiscSobolev.rotatingLine_two_eq_span]
    · simp [DiscSobolev.hemispherePartialIndex, hj, DiscSobolev.rotatingLine_zero_eq_span]
  rw [equatorTorusHemisphereTangentLoop, TotallyRealLoop.map_apply,
    DiscSobolev.splitRotatingLoop_apply]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply Submodule.mem_pi.2
    intro j _
    have hj := Submodule.mem_pi.1 hy j (mem_univ j)
    rw [hline j] at hj
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hj
    apply Submodule.mem_span_singleton.2
    refine ⟨r, ?_⟩
    change r • (Complex.I * ((if j = i then Circle.expLoop t else 1 : Circle) : ℂ)) = Complex.I * y j
    rw [← hr, mul_smul_comm]
  · intro hx
    have h (j : Fin n) : ∃ r : ℝ,
        r • (Complex.I * ((if j = i then Circle.expLoop t else 1 : Circle) : ℂ)) = x j :=
      Submodule.mem_span_singleton.1 (Submodule.mem_pi.1 hx j (mem_univ j))
    choose r hr using h
    let y (j : Fin n) : ℂ := r j • ((if j = i then Circle.expLoop t else 1 : Circle) : ℂ)
    refine ⟨y, Submodule.mem_pi.2 (fun j _ ↦ ?_), ?_⟩
    · rw [hline j]
      exact Submodule.mem_span_singleton.2 ⟨r j, rfl⟩
    · funext j
      change Complex.I * (r j • ((if j = i then Circle.expLoop t else 1 : Circle) : ℂ)) = x j
      rw [mul_smul_comm]
      exact hr j

/-- A map from the product-equator pair may be tested on its explicit
hemisphere disks. This form allows the actual extending frames to be pushed
through a target coordinate change without transporting the global section. -/
theorem complexLineSectionWinding_torus_push_eq_of_hemispherePlanes {n : ℕ}
    {P : TopPair.{0}} {ι : Type}
    (C : VectorBundleCore ℂ P.fst (Fin n → ℂ) ι)
    (f : equatorTorusPair n ⟶ P)
    (s : P ⟶ thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hproj : ∀ x, (TopPair.Hom.fst s x).proj = x)
    (L : P.snd → Submodule ℝ (Fin n → ℂ)) (hL : ∀ p, IsComplexRealForm (L p))
    {L₀ : Submodule ℝ (Fin n → ℂ)} (h₀ : IsComplexRealForm L₀)
    (hray : ∀ p : P.snd,
      (TopPair.Hom.fst s (P.map p)).2 ∈ determinantSquareRay h₀ (hL p))
    (φ : (Fin n × Bool) → (D₂).fst → (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ))
    (hφ : ∀ v, Continuous (fun q : (D₂).fst × (Fin n → ℂ) ↦
      (⟨TopPair.Hom.fst (equatorTorusHemisphereMap v ≫ f) q.1,
        φ v q.1 q.2⟩ : C.TotalSpace)))
    (hplanes : ∀ (v : Fin n × Bool) (t : I),
      let z := (D₂).map (maslovDiskBoundaryPoint t)
      (Submodule.pi univ (fun j ↦ equatorTangentLine
        (if j = v.1 then Circle.expLoop t else 1))).map
          (((φ v z).toLinearEquiv : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) =
        L (TopPair.Hom.snd (equatorTorusHemisphereMap v ≫ f) (maslovDiskBoundaryPoint t))) :
    TopPair.singularHomologyMap f Zₘ 2 ≫ complexLineSectionWinding s =
      equatorTorusRelativeMaslov n := by
  apply equatorTorusRelativeHom_eq_maslov_of_hemispheres
  intro v
  rw [← equatorTorusHemisphereMap_class v, ConcreteCategory.comp_apply]
  change complexLineSectionWinding s
    ((TopPair.singularHomologyMap (equatorTorusHemisphereMap v) Zₘ 2 ≫
      TopPair.singularHomologyMap f Zₘ 2) complexOrientedDiskClass) = 2
  rw [← TopPair.singularHomologyMap_comp]
  calc
    _ = (equatorTorusHemisphereTangentLoop v.1).maslovIndex :=
      complexLineSectionWinding_disk_eq_maslovIndex_of_ambientFrame s hproj L hL h₀ hray
        (equatorTorusHemisphereMap v ≫ f) (φ v) (hφ v) (equatorTorusHemisphereTangentLoop v.1)
        (fun t ↦ by rw [equatorTorusHemisphereTangentLoop_apply]; exact hplanes v t)
    _ = 2 := maslovIndex_equatorTorusHemisphereTangentLoop v.1

/-- The actual squared determinant pairing on the product equator is the
existing sum of the factor pairings as soon as the genuine boundary tangent
planes are read in their explicit extending hemisphere charts. -/
theorem complexLineSectionWinding_equatorTorus_eq_of_hemispherePlanes {n : ℕ}
    (s : equatorTorusPair n ⟶
      thomPair ℂ (squaredDeterminantCore (equatorTorusComplexTangentCore n)).Fiber)
    (hproj : ∀ x, (TopPair.Hom.fst s x).proj = x)
    (L : (equatorTorusPair n).snd → Submodule ℝ (Fin n → ℂ))
    (hL : ∀ p, IsComplexRealForm (L p))
    {L₀ : Submodule ℝ (Fin n → ℂ)} (h₀ : IsComplexRealForm L₀)
    (hray : ∀ p : (equatorTorusPair n).snd,
      (TopPair.Hom.fst s ((equatorTorusPair n).map p)).2 ∈ determinantSquareRay h₀ (hL p))
    (hplanes : ∀ (v : Fin n × Bool) (t : I),
      let z := (D₂).map (maslovDiskBoundaryPoint t)
      (Submodule.pi univ (fun j ↦ equatorTangentLine
        (if j = v.1 then Circle.expLoop t else 1))).map
          (((equatorTorusHemisphereFrame v z).toLinearEquiv :
            (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) =
        L (TopPair.Hom.snd (equatorTorusHemisphereMap v) (maslovDiskBoundaryPoint t))) :
    complexLineSectionWinding s = equatorTorusRelativeMaslov n := by
  apply equatorTorusRelativeHom_eq_maslov_of_hemispheres
  intro v
  rw [← equatorTorusHemisphereMap_class v]
  calc
    _ = (equatorTorusHemisphereTangentLoop v.1).maslovIndex :=
      complexLineSectionWinding_disk_eq_maslovIndex_of_ambientFrame s hproj L hL h₀ hray
        (equatorTorusHemisphereMap v) (equatorTorusHemisphereFrame v)
        (continuous_equatorTorusHemisphereFrame v) (equatorTorusHemisphereTangentLoop v.1)
        (fun t ↦ by rw [equatorTorusHemisphereTangentLoop_apply]; exact hplanes v t)
    _ = 2 := maslovIndex_equatorTorusHemisphereTangentLoop v.1

end JainFirst
