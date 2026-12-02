module

public import JainFirst.Pairwise.NativeGraphBreakWeights
import all JainFirst.TrineTopologicalFrame
import all JainFirst.Pairwise.NativeGraphCoefficientTopology
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete retractions onto the literal graph stages

Radial projection, orthogonalization of each vertex trine, and the actual
antidiagonal/equator projections give neighbourhood retractions in the same
linear space of dart vectors. No choice of a smooth Floer datum is involved.
-/

@[expose] public noncomputable section

open Classical Filter Function Metric Set Topology
open scoped BigOperators ContDiff Manifold RealInnerProductSpace

namespace JainFirst.Pairwise.GraphCoefficients

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "F" => (Dart E → Vec3)

private def ray (x : Vec3) : Vec3 := ‖x‖⁻¹ • x

private theorem norm_ray {x : Vec3} (hx : x ≠ 0) : ‖ray x‖ = 1 := by
  rw [ray, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

private theorem ray_fix {x : Vec3} (hx : ‖x‖ = 1) : ray x = x := by simp [ray, hx]

private theorem ray_pos_smul {x : Vec3} (hx : x ≠ 0) {a : ℝ} (ha : 0 < a) :
    ray (a • x) = ray x := by
  rw [ray, ray, norm_smul, Real.norm_of_nonneg ha.le, smul_smul]
  congr 1
  field_simp [ha.ne', norm_ne_zero_iff.mpr hx]

private theorem ray_neg (x : Vec3) : ray (-x) = -ray x := by simp [ray]

private theorem continuous_ray_of {A : Type} [TopologicalSpace A] {f : A → Vec3}
    (hf : Continuous f) (hn : ∀ x, f x ≠ 0) : Continuous (fun x ↦ ray (f x)) :=
  (hf.norm.inv₀ (fun x ↦ norm_ne_zero_iff.mpr (hn x))).smul hf

private def sphereRay (x : Vec3) (hx : x ≠ 0) : UnitSphere :=
  ⟨ray x, mem_sphere_zero_iff_norm.mpr (norm_ray hx)⟩

private theorem nonzero_sphere (x : UnitSphere) : (x : Vec3) ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp x.property).trans_ne one_ne_zero)

private def dartVec : C(Ambient E, F) :=
  ⟨fun x d ↦ x d, continuous_pi fun d ↦ continuous_subtype_val.comp (continuous_apply d)⟩

private def nonzeroDarts (f : F → F) : Set F := {x | ∀ d, f x d ≠ 0}

private theorem isOpen_nonzeroDarts {f : F → F} (hf : Continuous f) :
    IsOpen (nonzeroDarts f) := by
  have he : nonzeroDarts f = ⋂ d : Dart E, {x | f x d ≠ 0} := by ext x; simp [nonzeroDarts]
  rw [he]
  exact isOpen_iInter_of_finite fun d ↦ isOpen_ne_fun ((continuous_apply d).comp hf) continuous_const

private def dartRay (f : F → F) (hf : Continuous f) : C(nonzeroDarts f, Ambient E) where
  toFun x d := sphereRay (f x.val d) (x.property d)
  continuous_toFun := continuous_pi fun d ↦
    (continuous_ray_of ((continuous_apply d).comp (hf.comp continuous_subtype_val))
      (fun x : nonzeroDarts f ↦ x.property d)).subtype_mk _

omit [Fintype E] in
private theorem ambient_mem (x : Ambient E) : dartVec x ∈ nonzeroDarts id :=
  fun d ↦ nonzero_sphere (x d)

omit [Fintype E] in
private theorem ambient_fix (x : Ambient E) :
    dartRay id continuous_id ⟨dartVec x, ambient_mem x⟩ = x := by
  funext d
  exact Subtype.ext (ray_fix (mem_sphere_zero_iff_norm.mp (x d).property))

private def planePart (x : Vec3) : Vec3 :=
  x - (x 2) • EuclideanSpace.single (2 : Fin 3) 1

private theorem continuous_planePart : Continuous planePart :=
  continuous_id.sub ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).continuous.smul continuous_const)

private theorem planePart_zero_coord (x : Vec3) : planePart x 2 = 0 := by
  simp [planePart, PiLp.sub_apply, PiLp.smul_apply]

private def stageVec (s : Finset E) (x : F) (d : Dart E) : Vec3 :=
  if d.1 ∈ s then
    if d.2 then -(x (d.1, false) - x (d.1, true)) else x (d.1, false) - x (d.1, true)
  else planePart (x d)

omit [Fintype E] in
private theorem continuous_stageVec (s : Finset E) : Continuous (stageVec s) := by
  apply continuous_pi
  rintro ⟨e, b⟩
  by_cases he : e ∈ s
  · cases b
    · simp only [stageVec, he, ite_true, Bool.false_eq_true, ite_false]
      exact (continuous_apply (e, false)).sub (continuous_apply (e, true))
    · simp only [stageVec, he, ite_true]
      exact ((continuous_apply (e, false)).sub (continuous_apply (e, true))).neg
  · simp only [stageVec, he, ite_false]
    exact continuous_planePart.comp (continuous_apply (e, b))

omit [Fintype E] in
private theorem stageVec_on_stage (s : Finset E) (x : edgeStage s) (d : Dart E) :
    stageVec s (dartVec x.val) d =
      if d.1 ∈ s then (2 : ℝ) • (x.val d : Vec3) else (x.val d : Vec3) := by
  rcases d with ⟨e, b⟩
  by_cases he : e ∈ s
  · have hb : (x.val (e, true) : Vec3) = -(x.val (e, false) : Vec3) := by
      simpa only [he, ite_true] using x.property e
    cases b
    · change (if e ∈ s then (x.val (e, false) : Vec3) - x.val (e, true)
          else planePart (x.val (e, false))) =
          (if e ∈ s then (2 : ℝ) • (x.val (e, false) : Vec3) else x.val (e, false))
      rw [ite_eq_left he, ite_eq_left he, hb]
      module
    · change (if e ∈ s then -((x.val (e, false) : Vec3) - x.val (e, true))
          else planePart (x.val (e, true))) =
          (if e ∈ s then (2 : ℝ) • (x.val (e, true) : Vec3) else x.val (e, true))
      rw [ite_eq_left he, ite_eq_left he, hb]
      module
  · have hb : ∀ k : Bool, (x.val (e, k) : Vec3) 2 = 0 := by
      simpa only [he, ite_false] using x.property e
    change (if e ∈ s then _ else planePart (x.val (e, b))) =
      (if e ∈ s then (2 : ℝ) • (x.val (e, b) : Vec3) else x.val (e, b))
    rw [ite_eq_right he, ite_eq_right he]
    simp [planePart, hb b]

omit [Fintype E] in
private theorem stage_mem (s : Finset E) (x : edgeStage s) :
    dartVec x.val ∈ nonzeroDarts (stageVec s) := by
  intro d
  rw [stageVec_on_stage]
  split_ifs
  · exact smul_ne_zero (by norm_num) (nonzero_sphere (x.val d))
  · exact nonzero_sphere (x.val d)

omit [Fintype E] in
private theorem stageRay_mem (s : Finset E) (x : nonzeroDarts (stageVec s)) :
    dartRay (stageVec s) (continuous_stageVec s) x ∈ edgeStage s := by
  intro e
  by_cases he : e ∈ s
  · simp only [he, ite_true]
    change ray (stageVec s x.val (e, true)) = -ray (stageVec s x.val (e, false))
    simp only [stageVec, he, ite_true, Bool.false_eq_true, ite_false, ray_neg]
  · simp only [he, ite_false]
    intro b
    change ray (stageVec s x.val (e, b)) 2 = 0
    simp [stageVec, he, ray, PiLp.smul_apply, planePart_zero_coord]

private def stageRay (s : Finset E) : C(nonzeroDarts (stageVec s), edgeStage s) :=
  ⟨fun x ↦ ⟨dartRay (stageVec s) (continuous_stageVec s) x, stageRay_mem s x⟩,
    (dartRay (stageVec s) (continuous_stageVec s)).continuous.subtype_mk _⟩

omit [Fintype E] in
private theorem stage_fix (s : Finset E) (x : edgeStage s) :
    stageRay s ⟨dartVec x.val, stage_mem s x⟩ = x := by
  apply Subtype.ext
  funext d
  apply Subtype.ext
  change ray (stageVec s (dartVec x.val) d) = (x.val d : Vec3)
  rw [stageVec_on_stage]
  split_ifs
  · rw [ray_pos_smul (nonzero_sphere (x.val d)) (by norm_num)]
    exact ray_fix (mem_sphere_zero_iff_norm.mp (x.val d).property)
  · exact ray_fix (mem_sphere_zero_iff_norm.mp (x.val d).property)

private def perpendicularPart (x y : Vec3) : Vec3 :=
  ‖x‖ ^ 2 • y - ⟪x, y⟫ • x

private theorem continuous_perpendicularPart {A : Type} [TopologicalSpace A]
    {x y : A → Vec3} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun q ↦ perpendicularPart (x q) (y q)) :=
  ((hx.norm.pow 2).smul hy).sub ((hx.inner (𝕜 := ℝ) hy).smul hx)

private theorem inner_perpendicularPart (x y : Vec3) : ⟪x, perpendicularPart x y⟫ = 0 := by
  rw [perpendicularPart, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

private def vertexDomain : Set F :=
  {x | ∀ v, x (φ v 0).val ≠ 0 ∧
    perpendicularPart (x (φ v 0).val) (x (φ v 1).val) ≠ 0}

omit [Fintype E] in
private theorem isOpen_vertexDomain : IsOpen (vertexDomain G φ) := by
  have he : vertexDomain G φ = ⋂ v : V,
      ({x : F | x (φ v 0).val ≠ 0} ∩
        {x : F | perpendicularPart (x (φ v 0).val) (x (φ v 1).val) ≠ 0}) := by
    ext x; simp [vertexDomain]
  rw [he]
  exact isOpen_iInter_of_finite fun v ↦
    (isOpen_ne_fun (continuous_apply (φ v 0).val) continuous_const).inter
      (isOpen_ne_fun (continuous_perpendicularPart (continuous_apply (φ v 0).val)
        (continuous_apply (φ v 1).val)) continuous_const)

private def vertexFrame (v : V) (x : vertexDomain G φ) : TrineTopologicalFrame :=
  ⟨![ray (x.val (φ v 0).val),
      ray (perpendicularPart (x.val (φ v 0).val) (x.val (φ v 1).val))], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨norm_ray (x.property v).1, norm_ray (x.property v).2, ?_⟩
    rw [ray, ray, real_inner_smul_left, real_inner_smul_right, inner_perpendicularPart]
    simp⟩

omit [Fintype V] [Fintype E] in
private theorem continuous_vertexFrame (v : V) : Continuous (vertexFrame G φ v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h₀ := (continuous_apply (φ v 0).val).comp
    (continuous_subtype_val : Continuous (Subtype.val : vertexDomain G φ → F))
  have h₁ := (continuous_apply (φ v 1).val).comp
    (continuous_subtype_val : Continuous (Subtype.val : vertexDomain G φ → F))
  fin_cases i
  · exact continuous_ray_of h₀ (fun x ↦ (x.property v).1)
  · exact continuous_ray_of (continuous_perpendicularPart h₀ h₁) (fun x ↦ (x.property v).2)

private def readTrine (x : G.vertexConstraint) (v : V) : TrineLevel :=
  ⟨vertexProjection G φ v x.val, vertexProjection_mem G φ v x.val x.property⟩

private theorem perpendicularPart_of_trine (p : TrineLevel) :
    perpendicularPart p.val.1 p.val.2.1 = (Real.sqrt 3 / 2) • trinePerp p := by
  have hx := mem_sphere_zero_iff_norm.mp p.val.1.property
  have hScale : Real.sqrt 3 / 2 * (Real.sqrt 3)⁻¹ = (1 / 2 : ℝ) := by
    field_simp [rootThree_ne_zero]
  rw [perpendicularPart, hx, inner_trinePair, trinePerp, smul_smul, hScale]
  norm_num
  module

omit [Fintype V] in
private theorem vertex_mem (x : G.vertexConstraint) : dartVec x.val ∈ vertexDomain G φ := by
  intro v
  refine ⟨nonzero_sphere (x.val (φ v 0).val), ?_⟩
  let p := readTrine G φ x v
  change perpendicularPart p.val.1 p.val.2.1 ≠ 0
  rw [perpendicularPart_of_trine]
  exact smul_ne_zero (by positivity)
    (norm_ne_zero_iff.mp ((norm_trinePerp p).trans_ne one_ne_zero))

omit [Fintype V] in
private theorem vertexFrame_fix (x : G.vertexConstraint) (v : V) :
    vertexFrame G φ v ⟨dartVec x.val, vertex_mem G φ x⟩ =
      trineHomeomorphTopologicalFrame (readTrine G φ x v) := by
  let p := readTrine G φ x v
  apply Subtype.ext
  funext i
  fin_cases i
  · change ray p.val.1 = (p.val.1 : Vec3)
    exact ray_fix (mem_sphere_zero_iff_norm.mp p.val.1.property)
  · change ray (perpendicularPart p.val.1 p.val.2.1) = trinePerp p
    rw [perpendicularPart_of_trine]
    rw [ray_pos_smul (norm_ne_zero_iff.mp ((norm_trinePerp p).trans_ne one_ne_zero)) (by positivity)]
    exact ray_fix (norm_trinePerp p)

private def vertexRay : C(vertexDomain G φ, G.vertexConstraint) :=
  (vertexParam G φ).comp
    ⟨fun x v ↦ trineHomeomorphTopologicalFrame.symm (vertexFrame G φ v x),
      continuous_pi fun v ↦
        trineHomeomorphTopologicalFrame.symm.continuous.comp (continuous_vertexFrame G φ v)⟩

omit [Fintype V] in
private theorem vertex_fix (x : G.vertexConstraint) :
    vertexRay G φ ⟨dartVec x.val, vertex_mem G φ x⟩ = x := by
  have he : (fun v ↦ trineHomeomorphTopologicalFrame.symm
      (vertexFrame G φ v ⟨dartVec x.val, vertex_mem G φ x⟩)) = readTrine G φ x := by
    funext v
    rw [vertexFrame_fix, Homeomorph.symm_apply_apply]
  change vertexParam G φ (fun v ↦ trineHomeomorphTopologicalFrame.symm
    (vertexFrame G φ v ⟨dartVec x.val, vertex_mem G φ x⟩)) = x
  rw [he]
  apply Subtype.ext
  funext d
  let v := G.vertex d
  let i := (φ v).symm ⟨d, rfl⟩
  have hd : (φ v i).val = d := congrArg Subtype.val ((φ v).apply_symm_apply ⟨d, rfl⟩)
  change vertexAssembly G φ (readTrine G φ x) d = x.val d
  rw [← hd, vertexAssembly_numbered]
  change ((trineSphereProjection i).comp (vertexProjection G φ v)) x.val = _
  rw [vertexProjection_coordinate]
  rfl

include φ in
/-- The shared dart-vector space supplies actual open neighbourhood
projections for the ambient and both literal graph-stage labels. -/
theorem exists_stageSquareNeighborhoodRetracts (s : Finset E) :
    Nonempty (SquareNeighborhoodRetracts (Ambient E) F G.vertexConstraint (edgeStage s)) := by
  let S : Bool → Set F := Bool.rec (vertexDomain G φ) (nonzeroDarts (stageVec s))
  let side : ∀ b, C(↥(S b), ↥(squareRetractLabel G.vertexConstraint (edgeStage s) b)) :=
    fun b ↦ by
      cases b
      · exact vertexRay G φ
      · exact stageRay s
  refine ⟨{
    embedding := dartVec
    ambientDomain := nonzeroDarts id
    ambientOpen := isOpen_nonzeroDarts continuous_id
    ambient := dartRay id continuous_id
    ambient_mem := ambient_mem
    ambient_fix := ambient_fix
    sideDomain := S
    sideOpen := ?_
    side := side
    side_mem := ?_
    side_fix := ?_ }⟩
  · intro b
    cases b
    · exact isOpen_vertexDomain G φ
    · exact isOpen_nonzeroDarts (continuous_stageVec s)
  · intro b
    cases b
    · exact vertex_mem G φ
    · exact stage_mem s
  · intro b
    cases b
    · exact vertex_fix G φ
    · exact stage_fix s

private theorem compact_of_compact_parameter {A X : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace X] {L : Set X} (p : C(A, L)) (hp : Surjective p) : IsCompact L := by
  have he : range (fun a ↦ (p a).val) = L := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact (p a).property
    · intro hx
      obtain ⟨a, ha⟩ := hp ⟨x, hx⟩
      exact ⟨a, congrArg Subtype.val ha⟩
  rw [← he]
  exact isCompact_range (continuous_subtype_val.comp p.continuous)

/-- The Laurent monomials of the literal graph stage multiply on the
two-level end from geometric cut controls. The compact brane projections are
constructed, not hypotheses of this stage specialization. -/
theorem eventually_actualStageStripUnitMonomial_eq_two_level_of_cut_controls
    {P K : Type} {p : Filter P} [CommMonoid K]
    {s : Finset E} {D : StripData (sphereProductForm (Dart E))}
    {input middle output : HamiltonianChord D G.vertexConstraint (edgeStage s)}
    (f : E → Kˣ) (w : P → Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle)
    (hctrl : ∀ ε > 0, ∀ᶠ n in p, Nonempty (TwoLevelCutControl (w n) u v ε)) :
    ∀ᶠ n in p, (∏ e, f e ^ stageStripExponent G φ (w n) e) =
      (∏ e, f e ^ stageStripExponent G φ u e) * (∏ e, f e ^ stageStripExponent G φ v e) := by
  obtain ⟨R⟩ := exists_stageSquareNeighborhoodRetracts G φ s
  have hcV := compact_of_compact_parameter (vertexParam G φ) (vertexParam_surjective G φ)
  have hcS := compact_of_compact_parameter (stageParam s) (stageParam_surjective s)
  exact eventually_stageStripUnitMonomial_eq_two_level_of_cut_controls
    G φ R hcV hcS f w u v hctrl

end JainFirst.Pairwise.GraphCoefficients
