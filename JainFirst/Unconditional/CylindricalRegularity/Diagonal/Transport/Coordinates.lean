module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.ModelChange
public import JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Package T: the selected-edge coordinate change (agent `dtt`)

Plan: `research/agents/cyl_end_data/diagonal/survey/PLAN.md` (§3 step 9). The ingredients of the second chart transport
of package T, along the time-independent diffeomorphism `coordinates edge : (Dart E → S²) → Compact edge`
(`NativeCylindricalSelectedEdgeReindex.lean:49`):

* `coordinateModelIsometry`: the same coordinate extraction on the model spaces, an isometry of the sup norms; it is
  literally the differential of `coordinates edge` (`coordinates_derivative`) and its inverse that of `assemble edge`;
* `coordinatesMap`: composition of compactified maps with `coordinates edge`;
* `compactData_stripResidual`: for a zero-Hamiltonian datum `P` (the final frame), the residual of the compact datum
  `compactData edge P` (`NativeCylindricalOriginalEndSplitData.lean:90`) at `coordinates ∘ m` is the coordinate
  differential of the residual of `P` at `m` (the structure is intertwined by `compactData_intertwines`);
* `exists_mfderiv_comp_iff₂`: brane tangents of `g ∘ f` correspond to those of `f` under an injective map `g` between
  two manifolds with injective differentials (the two-manifold form of `exists_mfderiv_comp_iff`).
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Square" => ChordInterval × ChordInterval
local notation "S" => 𝓘(ℝ, ℝ × ℝ)

/-! ## Tangents of a composite with a map between two manifolds -/

section Heterogeneous

variable {E H M E' H' M' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']

/-- Tangent images of a composite `g ∘ f` at a point of `g`'s image correspond to tangent images of `f` under the
injective differential of an injective `g : M → M'`. -/
theorem exists_mfderiv_comp_iff₂ {F G N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    (f : N → M) (hf : ∀ y, MDifferentiableAt J I f y) (g : M → M') (hg : Injective g)
    (hgd : ∀ p, MDifferentiableAt I I' g p) (hDg : ∀ p, Injective (mfderiv I I' g p))
    {z : M'} {p : M} {v : E'} {w : E} (hp : g p = z) (hw : (mfderiv I I' g p w : E') = v) :
    (∃ y : N, (g ∘ f) y = z ∧ ∃ a : TangentSpace J y, (mfderiv J I' (g ∘ f) y a : E') = v) ↔
      (∃ y : N, f y = p ∧ ∃ a : TangentSpace J y, (mfderiv J I f y a : E) = w) := by
  constructor
  · rintro ⟨y, hy, a, ha⟩
    have hfy : f y = p := hg (hy.trans hp.symm)
    refine ⟨y, hfy, a, ?_⟩
    subst hfy
    have hc := DFunLike.congr_fun (mfderiv_comp y (hgd (f y)) (hf y)) a
    exact hDg (f y) ((hc.symm.trans ha).trans hw.symm)
  · rintro ⟨y, hy, a, ha⟩
    subst hy
    refine ⟨y, hp, a, ?_⟩
    have hc := DFunLike.congr_fun (mfderiv_comp y (hgd (f y)) (hf y)) a
    exact hc.trans ((congrArg (mfderiv I I' g (f y)) ha).trans hw)

end Heterogeneous

/-! ## The coordinate change -/

section Coordinates

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "Full" => (Dart E → UnitSphere)
local notation "Iπ" => sphereProductModel (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Fcompact" => ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
    (RemainingDart edge → EuclideanSpace ℝ (Fin 2)))
local notation "IK" => compactModel edge
local notation "σfull" => sphereProductForm (Dart E)

/-- The selected-edge coordinate extraction on the model spaces. -/
def coordinateModelLinearEquiv : Fibre ≃ₗ[ℝ] Fcompact where
  toFun v := ((v (edge, false), v (edge, true)), fun d ↦ v d.val)
  invFun w := fun d ↦ if h : d.1 = edge then (if d.2 then w.1.2 else w.1.1) else w.2 ⟨d, h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    funext d
    rcases d with ⟨f, b⟩
    by_cases hf : f = edge
    · subst hf
      cases b <;> simp
    · simp [hf]
  right_inv w := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp
    · funext d
      simp [d.property]

/-- The model coordinate extraction preserves the sup norms. -/
theorem coordinateModelLinearEquiv_norm (v : Fibre) : ‖coordinateModelLinearEquiv edge v‖ = ‖v‖ := by
  apply le_antisymm
  · refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨norm_le_pi_norm v _, norm_le_pi_norm v _⟩, ?_⟩
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun d ↦ norm_le_pi_norm v d.val
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun d ↦ ?_
    rcases d with ⟨f, b⟩
    by_cases hf : f = edge
    · subst hf
      cases b
      · exact (norm_fst_le (coordinateModelLinearEquiv f v).1).trans (norm_fst_le _)
      · exact (norm_snd_le (coordinateModelLinearEquiv f v).1).trans (norm_fst_le _)
    · exact (norm_le_pi_norm (coordinateModelLinearEquiv edge v).2 ⟨(f, b), hf⟩).trans (norm_snd_le _)

/-- **The model isometry of the coordinate change.** -/
def coordinateModelIsometry : Fibre ≃ₗᵢ[ℝ] Fcompact :=
  { coordinateModelLinearEquiv edge with norm_map' := coordinateModelLinearEquiv_norm edge }

/-- The differential of `coordinates edge` is the model isometry. -/
theorem coordinates_derivative_eq (x : Full) (v : TangentSpace Iπ x) :
    (mfderiv Iπ IK (coordinates edge) x v : Fcompact) = coordinateModelIsometry edge v :=
  coordinates_derivative edge x v

/-- The differential of `assemble edge` is the inverse model isometry. -/
theorem assemble_derivative_eq (p : Compact edge) (v : TangentSpace IK p) :
    (mfderiv IK Iπ (assemble edge) p v : Fibre) = (coordinateModelIsometry edge).symm v :=
  assemble_derivative edge p v

/-- The coordinate differential as a tangent equivalence. -/
def coordinateTangentEquiv (x : Full) : TangentSpace Iπ x ≃L[ℝ] TangentSpace IK (coordinates edge x) :=
  (coordinateModelIsometry edge).toContinuousLinearEquiv

theorem coordinateTangentEquiv_apply (x : Full) (v : TangentSpace Iπ x) :
    coordinateTangentEquiv edge x v = mfderiv Iπ IK (coordinates edge) x v :=
  (coordinates_derivative_eq edge x v).symm

theorem injective_coordinates : Injective (coordinates edge) :=
  LeftInverse.injective (assemble_coordinates edge)

theorem injective_mfderiv_coordinates (x : Full) : Injective (mfderiv Iπ IK (coordinates edge) x) :=
  fun a b h ↦ (coordinateModelIsometry edge).injective
    ((coordinates_derivative_eq edge x a).symm.trans (h.trans (coordinates_derivative_eq edge x b)))

/-- Composition of compactified maps with the coordinate change. -/
def coordinatesMap (m : C(Square, Full)) : C(Square, Compact edge) :=
  (⟨coordinates edge, (contMDiff_coordinates edge).continuous⟩ : C(Full, Compact edge)).comp m

theorem stripMap_coordinatesMap (m : C(Square, Full)) (w : ℝ × ℝ) :
    stripMap (coordinatesMap edge m) w = coordinates edge (stripMap m w) := rfl

/-- The compact structure read on coordinate images. -/
theorem compactData_tangentEndomorphism_coordinates (P : StripData σfull) (t : ℝ) (z : Full)
    (a : Fibre) :
    ((compactData edge P).complexStructure.tangentEndomorphism (t, coordinates edge z)
      (coordinateModelIsometry edge a) : Fcompact) =
      coordinateModelIsometry edge (P.complexStructure.tangentEndomorphism (t, z) a) := by
  have h := compactData_intertwines edge P t (coordinates edge z) (coordinateModelIsometry edge a)
  rw [assemble_derivative_eq, assemble_derivative_eq, LinearIsometryEquiv.symm_apply_apply,
    assemble_coordinates] at h
  rw [← h, LinearIsometryEquiv.apply_symm_apply]

/-- **Covariance of the residual under the coordinate change.** For a zero-Hamiltonian datum `P`, a compactified
map `m` smooth on the closed strip and an interior point `w`, the residual of `coordinatesMap edge m` in
`compactData edge P` is the coordinate differential of the residual of `m` in `P`. -/
theorem compactData_stripResidual (P : StripData σfull) (hP : ∀ t x, P.hamiltonian (t, x) = 0)
    (m : C(Square, Full)) (hm : ContMDiffOn S Iπ ∞ (stripMap m) closedStrip) {w : ℝ × ℝ}
    (hw : w ∈ openStrip) :
    (stripResidual (compactData edge P) (coordinatesMap edge m) w : Fcompact) =
      coordinateModelIsometry edge (stripResidual P m w) := by
  have hf : MDifferentiableAt S Iπ (stripMap m) w :=
    (hm.contMDiffAt (closedStrip_mem_nhds_of_mem_openStrip hw)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt Iπ IK (coordinates edge) (stripMap m w) :=
    ((contMDiff_coordinates edge) (stripMap m w)).mdifferentiableAt (by simp)
  have hD (a : ℝ × ℝ) : (mfderiv S IK (stripMap (coordinatesMap edge m)) w a : Fcompact) =
      coordinateModelIsometry edge (mfderiv S Iπ (stripMap m) w a) := by
    have hcomp : stripMap (coordinatesMap edge m) = coordinates edge ∘ stripMap m := rfl
    rw [hcomp, mfderiv_comp w hg hf]
    exact coordinates_derivative_eq edge _ _
  have hH : (fun x ↦ P.hamiltonian (w.2, x)) = fun _ ↦ 0 := funext fun x ↦ hP w.2 x
  have hX : (σfull).hamiltonianVectorField (fun x ↦ P.hamiltonian (w.2, x)) (stripMap m w) = 0 := by
    rw [hH, SmoothTwoForm.hamiltonianVectorField_const]
    rfl
  have hXc : (compactForm edge).hamiltonianVectorField
      (fun x ↦ (compactData edge P).hamiltonian (w.2, x)) (stripMap (coordinatesMap edge m) w) = 0 := by
    rw [show (fun x ↦ (compactData edge P).hamiltonian (w.2, x)) = fun _ ↦ 0 from rfl,
      SmoothTwoForm.hamiltonianVectorField_const]
    rfl
  unfold stripResidual stripTimeDerivative
  rw [hX, hXc, sub_zero, sub_zero, hD, hD, map_add]
  congr 1
  exact compactData_tangentEndomorphism_coordinates edge P w.2 (stripMap m w) _

end Coordinates

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport
