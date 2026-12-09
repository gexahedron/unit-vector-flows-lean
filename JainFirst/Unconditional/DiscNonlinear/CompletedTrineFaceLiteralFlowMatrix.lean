module

public import JainFirst.Pairwise.TrineHeightFlowStructure
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCore
import all JainFirst.Pairwise.TrineHeightChords
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The local-S Hamiltonian's *actual* two-time flow in physical sphere
coordinates. Its matrix and its inverse are smooth before disc scale choice. -/

@[expose] public noncomputable section

open Function LieAlgebra.Orthogonal Manifold Matrix NormedSpace Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open JainFirst.Floer JainFirst.Floer.V4 Pairwise.TrineAmbient
open JainFirst.Analysis JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev flowDiscRawVector (v : UnitSphere) : Fin 3 → ℝ := ofLp (v : Vec3)

def localFaceHeightAxis (height : ℝ) (i : Fin 3) : Vec3 :=
  toLp 2 ![-(if i = 0 then height else 0), 0, 0]

def localFaceFlowMatrix (height time : ℝ) (i : Fin 3) : M₃ :=
  (sphereHeightRotation (localFaceHeightAxis height i) time : SO₃).val

theorem localFaceFlowMatrix_SO (height time : ℝ) (i : Fin 3) :
    localFaceFlowMatrix height time i ∈ SO₃ := (sphereHeightRotation _ _).property

theorem localFaceFlowMatrix_mul_neg (height t : ℝ) (i : Fin 3) :
    localFaceFlowMatrix height t i * localFaceFlowMatrix height (-t) i = 1 := by
  let A : M₃ := soThreeEquiv ℝ (ofLp (localFaceHeightAxis height i))
  change exp (t • A) * exp ((-t) • A) = 1
  rw [neg_smul, ← exp_add_of_commute (Commute.refl (t • A)).neg_right,
    add_neg_cancel, exp_zero]

theorem contDiff_localFaceFlowMatrix (height : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun time ↦ localFaceFlowMatrix height time i) := by
  let A : M₃ := soThreeEquiv ℝ (ofLp (localFaceHeightAxis height i))
  have he : ContDiff ℝ ∞ (exp : M₃ → M₃) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ (exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact he.comp (contDiff_id.smul (contDiff_const (c := A)))

/-- These are the same local-S member and exact chart order as used in the
literal preglue, at arbitrary initial and final times. -/
theorem localFaceFlowMatrix_act {h : ℝ} (F : TrineKleinHilbertHeightFamily h)
    (a : HilbertParameters) (s t : ℝ) (p : TrineProduct) (i : Fin 3) :
    flowDiscRawVector (TrineReindex.toPi (chordFlow (F.data a) s t p) i) =
      localFaceFlowMatrix h (t - s) i *ᵥ flowDiscRawVector (TrineReindex.toPi p i) := by
  let q := TrineReindex.toPi p
  have hq : TrineReindex.toTuple q = p := TrineReindex.toTuple_toPi p
  have hT := congrArg (fun w ↦ TrineReindex.toPi w i) (toTuple_chordFlow (F.data a) s t q)
  rw [hq, TrineReindex.toPi_toTuple] at hT
  rw [← hT, chordFlow_eq_productRotation_of_height _ _ (piData_height_field (F.data a) h (F.height a))]
  have hAxis : localFaceHeightAxis h i = heightAxes h i := rfl
  rw [localFaceFlowMatrix, hAxis]
  exact TiltedTorus.sphereRotation_coordinates _ _

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.localFaceFlowMatrix_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.localFaceFlowMatrix_act
