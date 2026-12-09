module

public import JainFirst.EquatorTorusTangentCharts
public import JainFirst.EquatorTorusHemisphereFrame
import all JainFirst.DeterminantSquareSection
import all JainFirst.EquatorTorusTangentCharts
import all JainFirst.EquatorTorusHomology
import all JainFirst.EquatorTorusHemisphereFrame
import all JainFirst.DiscSplitMaslov
import all TauCeti.Topology.Category.TopPair

/-!
# The squared tangent determinant pairing of the product equator

The genuine tangent image in each extending hemisphere frame is the explicit
circle tangent loop. Evaluation on the hemisphere basis therefore identifies
the determinant pairing with the sum of the factor Maslov pairings.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "D₂" => maslovDiskPair

/-- The actual circle-product tangent image at a point of the equator support. -/
def equatorTorusSupportTangentPlane {n : ℕ} (p : (equatorTorusPair n).snd) :
    Submodule ℝ (Fin n → ℂ) :=
  equatorTorusTangentPlane ((equatorTorusHomeomorph n).symm p)

/-- The explicit extending hemisphere frame sends its circle tangent loop to
the actual differential image of any parametrization of the boundary point. -/
theorem equatorTorusTangentPlane_hemisphereFrame {n : ℕ} (v : Fin n × Bool) (t : I)
    (w : Fin n → Circle)
    (hw : equatorTorusInclusion n w = TopPair.Hom.fst (equatorTorusHemisphereMap v)
      ((D₂).map (maslovDiskBoundaryPoint t))) :
    (Submodule.pi univ (fun j ↦ equatorTangentLine
      (if j = v.1 then Circle.expLoop t else 1))).map
        (((equatorTorusHemisphereFrame v ((D₂).map (maslovDiskBoundaryPoint t))).toLinearEquiv :
          (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) = equatorTorusTangentPlane w := by
  let b (j : Fin n) : Bool := if j = v.1 then v.2 else false
  let c (j : Fin n) : Circle := if j = v.1 then Circle.expLoop t else 1
  let z := (D₂).map (maslovDiskBoundaryPoint t)
  let A := equatorTorusHemisphereFrame v z
  have hc : chartAt (Fin n → ℂ) (fun j ↦ hemispherePole (b j)) (equatorTorusInclusion n w) =
      fun j ↦ (c j : ℂ) := by
    rw [hw]
    funext j
    change chartAt (Fin n → ℂ) (equatorTorusHemispherePole v)
      (TopPair.Hom.fst (equatorTorusHemisphereMap v) ((D₂).map (maslovDiskBoundaryPoint t))) j = _
    rw [equatorTorusHemisphereMap_chart_boundary]
    dsimp only [c]
    split_ifs <;> rfl
  have hread := equatorTorusTangentPlane_hemisphereChart_of_coordinates b w c hc
  have hframe : A.symm.toLinearEquiv =
      coreChartFrame (P := equatorTorusPair n) (equatorTorusComplexTangentCore n)
        (achart (Fin n → ℂ) (equatorTorusHemispherePole v)) (equatorTorusInclusion n w) := by
    rw [hw]
    exact bundleCoreChartFrame_symm (P := equatorTorusPair n) _ _ _ _ z
  change (equatorTorusTangentPlane w).map
    (((coreChartFrame (P := equatorTorusPair n) (equatorTorusComplexTangentCore n)
      (achart (Fin n → ℂ) (equatorTorusHemispherePole v)) (equatorTorusInclusion n w)) :
        (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) = _ at hread
  rw [← hframe] at hread
  change (Submodule.pi univ (fun j ↦ equatorTangentLine (c j))).map
    ((A.toLinearEquiv : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) = _
  rw [← hread]
  ext x
  constructor
  · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    change A (A.symm q) ∈ equatorTorusTangentPlane w
    rw [A.apply_symm_apply]
    exact hq
  · intro hx
    refine ⟨A.symm x, ⟨x, hx, rfl⟩, ?_⟩
    exact A.apply_symm_apply x

/-- In the actual support presentation, the hemisphere loop is the genuine
tangent plane, with no supplied plane-identification hypothesis. -/
theorem equatorTorusSupportTangentPlane_hemisphereFrame {n : ℕ}
    (v : Fin n × Bool) (t : I) :
    (Submodule.pi univ (fun j ↦ equatorTangentLine
      (if j = v.1 then Circle.expLoop t else 1))).map
        (((equatorTorusHemisphereFrame v ((D₂).map (maslovDiskBoundaryPoint t))).toLinearEquiv :
          (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) =
      equatorTorusSupportTangentPlane
        (TopPair.Hom.snd (equatorTorusHemisphereMap v) (maslovDiskBoundaryPoint t)) := by
  let p := TopPair.Hom.snd (equatorTorusHemisphereMap v) (maslovDiskBoundaryPoint t)
  apply equatorTorusTangentPlane_hemisphereFrame
  calc
    equatorTorusInclusion n ((equatorTorusHomeomorph n).symm p) = p.val := by
      rw [← coe_equatorTorusHomeomorph_apply, Homeomorph.apply_symm_apply]
    _ = _ := TopPair.Hom.w_apply (equatorTorusHemisphereMap v) (maslovDiskBoundaryPoint t)

/-- The product of genuine circle tangent lines is a complex real form. -/
theorem pi_equatorTangentLine_isComplexRealForm {n : ℕ} (w : Fin n → Circle) :
    IsComplexRealForm (Submodule.pi univ (fun j ↦ equatorTangentLine (w j))) := by
  let A : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.piCongrRight fun j ↦
    LinearEquiv.smulOfNeZero ℂ ℂ (Complex.I * (w j : ℂ))
      (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero (w j)))
  have he : (DiscSobolev.splitRealPlane (Fin n)).map
      ((A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) =
        Submodule.pi univ (fun j ↦ equatorTangentLine (w j)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply Submodule.mem_pi.2
      intro j _
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_pi.1 hy j (mem_univ j))
      apply Submodule.mem_span_singleton.2
      refine ⟨r, ?_⟩
      change r • (Complex.I * (w j : ℂ)) = (Complex.I * (w j : ℂ)) * y j
      rw [← hr, mul_smul_comm, mul_one]
    · intro hx
      have h (j : Fin n) : ∃ r : ℝ, r • (Complex.I * (w j : ℂ)) = x j :=
        Submodule.mem_span_singleton.1 (Submodule.mem_pi.1 hx j (mem_univ j))
      choose r hr using h
      refine ⟨fun j ↦ r j • (1 : ℂ), Submodule.mem_pi.2 (fun j _ ↦
        Submodule.mem_span_singleton.2 ⟨r j, rfl⟩), ?_⟩
      funext j
      change (Complex.I * (w j : ℂ)) * (r j • (1 : ℂ)) = x j
      rw [mul_smul_comm, mul_one]
      exact hr j
  have h := DiscSobolev.splitRealPlane_maximal (ι := Fin n) |>.map_linearEquiv A
  rw [he] at h
  exact h

/-- The actual differential image of the product-equator parametrization is
a complex real form, as seen in any product hemisphere chart. -/
theorem equatorTorusTangentPlane_isComplexRealForm {n : ℕ} (w : Fin n → Circle) :
    IsComplexRealForm (equatorTorusTangentPlane w) := by
  let b : Fin n → Bool := fun _ ↦ false
  let A := coreChartFrame (P := equatorTorusPair n) (equatorTorusComplexTangentCore n)
    (achart (Fin n → ℂ) (fun j ↦ hemispherePole (b j))) (equatorTorusInclusion n w)
  have he := equatorTorusTangentPlane_hemisphereChart b w
  have h : IsComplexRealForm ((equatorTorusTangentPlane w).map
      ((A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ)) := by
    rw [show (equatorTorusTangentPlane w).map
        ((A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) = _ from he]
    exact pi_equatorTangentLine_isComplexRealForm _
  exact ((A.restrictScalars ℝ).isMaximalTotallyReal_map_iff (by
    apply LinearMap.ext
    intro x
    exact (A.map_smul Complex.I x).symm)).1 h

/-- The true support tangent planes satisfy the real-form condition required
by their squared determinant rays. -/
theorem equatorTorusSupportTangentPlane_isComplexRealForm {n : ℕ}
    (p : (equatorTorusPair n).snd) : IsComplexRealForm (equatorTorusSupportTangentPlane p) :=
  equatorTorusTangentPlane_isComplexRealForm _

/-- The squared determinant pairing of the genuine product-equator tangent
planes is exactly the already defined sum of the factor Maslov pairings. -/
theorem complexLineSectionWinding_equatorTorus_tangent_eq {n : ℕ}
    (s : equatorTorusPair n ⟶
      thomPair ℂ (squaredDeterminantCore (equatorTorusComplexTangentCore n)).Fiber)
    (hproj : ∀ x, (TopPair.Hom.fst s x).proj = x)
    {L₀ : Submodule ℝ (Fin n → ℂ)} (h₀ : IsComplexRealForm L₀)
    (hray : ∀ p : (equatorTorusPair n).snd,
      (TopPair.Hom.fst s ((equatorTorusPair n).map p)).2 ∈
        determinantSquareRay h₀ (equatorTorusSupportTangentPlane_isComplexRealForm p)) :
    complexLineSectionWinding s = equatorTorusRelativeMaslov n :=
  complexLineSectionWinding_equatorTorus_eq_of_hemispherePlanes s hproj
    equatorTorusSupportTangentPlane equatorTorusSupportTangentPlane_isComplexRealForm
    h₀ hray equatorTorusSupportTangentPlane_hemisphereFrame

end JainFirst
