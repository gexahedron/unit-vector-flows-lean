module

public import JainFirst.Pairwise.TrineArcCoefficients
public import JainFirst.Pairwise.TrineArcOperator

/-! The three complex coordinates of the actual trine arc linearization. -/

@[expose] public noncomputable section

open Set

namespace JainFirst.Pairwise.TrineAmbient

open Native.StripAnalysis

set_option autoImplicit false

local notation "pairComplex" => Complex.equivRealProdCLM.symm

/-- Bundle the three real coordinate pairs as complex numbers. -/
def trineArcSpaceComplexCoordinates : Space ≃ₗ[ℝ] (Fin 3 → ℂ) where
  toFun v := ![pairComplex v.1, pairComplex v.2.1, pairComplex v.2.2]
  invFun v := (Complex.equivRealProdCLM (v 0),
    (Complex.equivRealProdCLM (v 1), Complex.equivRealProdCLM (v 2)))
  left_inv v := by simp
  right_inv v := by
    funext i
    fin_cases i <;> exact Complex.equivRealProdCLM.symm_apply_apply _
  map_add' v w := by
    funext i
    fin_cases i <;> simp
  map_smul' r v := by
    funext i
    fin_cases i <;> simp

/-- Read the common-angle and two normal coordinates in their physical order. -/
def trineArcComplexCoordinates : TrineArcFibre ≃L[ℝ] (Fin 3 → ℂ) :=
  trineArcCoordinates.trans trineArcSpaceComplexCoordinates.toContinuousLinearEquiv

theorem trineArcComplexCoordinates_apply (v : TrineArcFibre) (i : Fin 3) :
    trineArcComplexCoordinates v i =
      ![pairComplex (trineArcCoordinates v).1, pairComplex (trineArcCoordinates v).2.1,
        pairComplex (trineArcCoordinates v).2.2] i := rfl

/-- The native boundary conditions are the three scalar trace conditions. -/
theorem trineArcComplexCoordinates_mem_planes (side : Bool) (s : ℝ) (v : TrineArcFibre) :
    trineArcComplexCoordinates v ∈ stripPiPlanes trineArcScalarPlanes side s ↔
      v ∈ trineArcPlanes side s := by
  simp only [stripPiPlanes, Submodule.mem_pi, mem_univ, true_implies]
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  cases side
  · simp only [trineArcScalarPlanes_false_mem]
    simp [trineArcComplexCoordinates_apply]
  · simp [trineArcScalarPlanes_true_mem, trineArcComplexCoordinates_apply]

/-- The actual weighted jet splits into the tangent crossing and two normal blocks. -/
theorem trineArcComplexCoordinates_jet (ε s : ℝ) (v ds dt : TrineArcFibre) (i : Fin 3) :
    trineArcComplexCoordinates
        (ds + trineArcPrincipal dt + (ε * Real.tanh (ε * s)) • trineArcTangentPart v) i =
      trineArcScalarJet ε i s
        (trineArcComplexCoordinates v i, trineArcComplexCoordinates ds i,
          trineArcComplexCoordinates dt i) := by
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, trineArcScalarJet]
  fin_cases i <;> apply Complex.ext <;>
    simp [trineArcComplexCoordinates_apply, Complex.mul_re, Complex.mul_im]

end JainFirst.Pairwise.TrineAmbient
