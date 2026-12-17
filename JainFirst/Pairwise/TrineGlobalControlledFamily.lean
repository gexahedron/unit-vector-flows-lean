module

public import JainFirst.Pairwise.TrineGlobalData
public import JainFirst.Pairwise.ScalarHalfChartConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The literal globally defined vertex data have the required uniform
one-sided chart control. Both readings use the same fixed smooth compatible
structure; their Hamiltonian vector fields and derivatives scale exactly. -/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Unconditional.Extraction.SmallEnergy

set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual global family has the identical fixed structure at both strip
edges, for every value of its Hamiltonian parameter. -/
theorem globalData_boundary_structure (ε : ℝ) (x : TrineProduct) :
    (globalData ε).complexStructure.tangentEndomorphism (0,x)=
      globalStructure.toEndomorphism x ∧
    (globalData ε).complexStructure.tangentEndomorphism (1,x)=
      globalStructure.toEndomorphism x := by
  constructor <;> ext v <;> exact globalData_structure ε _ x v

/-- The actual native vector field scales globally, including outside both
local chart tubes. -/
theorem globalData_hamiltonianVectorField_scalar (ε t : ℝ) (x : TrineProduct) :
    trineProductForm.hamiltonianVectorField
      (fun y ↦ (globalData ε).hamiltonian (t,y)) x =
      ε • trineProductForm.hamiltonianVectorField (globalHamiltonian 1) x := by
  have h : (fun y ↦ (globalData ε).hamiltonian (t,y))=ε • globalHamiltonian 1 :=
    funext (globalHamiltonian_linear ε)
  rw [h,SmoothTwoForm.hamiltonianVectorField_const_smul]

/-- The limit datum is exactly unperturbed. -/
theorem globalData_zero_hamiltonian (t : ℝ) (x : TrineProduct) :
    (globalData 0).hamiltonian (t,x)=0 := by
  rw [globalData_hamiltonian,globalHamiltonian_linear,zero_mul]

/-- The lower reading has a structure independent of the scalar parameter. -/
theorem stripLowerJ_globalData (ε : OnePoint ℕ → ℝ) :
    stripLowerJ (fun p ↦ globalData (ε p)) =
      fun _ ↦ stripLowerJ (fun _ ↦ globalData 1) ∞ := by
  funext p
  rw [stripLowerJ_eq,stripLowerJ_eq]
  rfl

/-- The upper reading has that same parameter-independent structure. -/
theorem stripUpperJ_globalData (ε : OnePoint ℕ → ℝ) :
    stripUpperJ (fun p ↦ globalData (ε p)) =
      fun _ ↦ stripUpperJ (fun _ ↦ globalData 1) ∞ := by
  funext p
  rw [stripUpperJ_eq,stripUpperJ_eq]
  rfl

/-- The exact global cutoff, not only its local germ, scales linearly in the
lower boundary reading. -/
theorem stripLowerKt_globalData (ε : OnePoint ℕ → ℝ) :
    stripLowerKt (fun p ↦ globalData (ε p)) =
      fun p ↦ ε p • stripLowerKt (fun _ ↦ globalData 1) ∞ := by
  funext p z x
  exact globalHamiltonian_linear (ε p) x

/-- The half-turn sign commutes with the same exact scalar multiplication. -/
theorem stripUpperKt_globalData (ε : OnePoint ℕ → ℝ) :
    stripUpperKt (fun p ↦ globalData (ε p)) =
      fun p ↦ ε p • stripUpperKt (fun _ ↦ globalData 1) ∞ := by
  funext p z x
  change -1*globalHamiltonian (ε p) x=ε p*(-1*globalHamiltonian 1 x)
  rw [globalHamiltonian_linear]
  ring

/-- The complete lower-boundary C²/C³ control follows from ordinary scalar
convergence for the already constructed global vertex datum. -/
theorem globalData_lower_chartConverge {ε : OnePoint ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ ↦ ε n) atTop (𝓝 (ε ∞)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    HalfChartDataConvergeWithin trineProductForm
      (stripLowerJ (fun p ↦ globalData (ε p))) stripZero
      (stripLowerKt (fun p ↦ globalData (ε p))) U := by
  rw [stripLowerJ_globalData,stripLowerKt_globalData]
  have h := halfChartDataConvergeWithin_scalar hε hU
    (contDiffOn_stripLowerJ (fun _ ↦ globalData 1) ∞)
    (contDiffOn_stripZero ambientForm_nondegenerate ∞)
    (contDiffOn_stripLowerKt ambientForm_nondegenerate (fun _ ↦ globalData 1) ∞)
  have hz : (fun p ↦ ε p • (stripZero ∞ : ℝ × ℝ → TrineProduct → ℝ))=stripZero := by
    funext p z x
    change ε p * 0=0
    exact mul_zero _
  rw [hz] at h
  exact h

/-- The complete upper-boundary C²/C³ control is proved for the actual
half-turn reading, including its negative Hamiltonian. -/
theorem globalData_upper_chartConverge {ε : OnePoint ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ ↦ ε n) atTop (𝓝 (ε ∞)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    HalfChartDataConvergeWithin trineProductForm
      (stripUpperJ (fun p ↦ globalData (ε p))) stripZero
      (stripUpperKt (fun p ↦ globalData (ε p))) U := by
  rw [stripUpperJ_globalData,stripUpperKt_globalData]
  have h := halfChartDataConvergeWithin_scalar hε hU
    (contDiffOn_stripUpperJ (fun _ ↦ globalData 1) ∞)
    (contDiffOn_stripZero ambientForm_nondegenerate ∞)
    (contDiffOn_stripUpperKt ambientForm_nondegenerate (fun _ ↦ globalData 1) ∞)
  have hz : (fun p ↦ ε p • (stripZero ∞ : ℝ × ℝ → TrineProduct → ℝ))=stripZero := by
    funext p z x
    change ε p * 0=0
    exact mul_zero _
  rw [hz] at h
  exact h

/-- Both convergence inputs needed by the native strip estimate are therefore
available on its precise unit source window. -/
theorem globalData_chartConverge_both {ε : OnePoint ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ ↦ ε n) atTop (𝓝 (ε ∞))) :
    HalfChartDataConvergeWithin trineProductForm
      (stripLowerJ (fun p ↦ globalData (ε p))) stripZero
      (stripLowerKt (fun p ↦ globalData (ε p))) (Metric.ball (0 : ℝ × ℝ) 1) ∧
    HalfChartDataConvergeWithin trineProductForm
      (stripUpperJ (fun p ↦ globalData (ε p))) stripZero
      (stripUpperKt (fun p ↦ globalData (ε p))) (Metric.ball (0 : ℝ × ℝ) 1) :=
  ⟨globalData_lower_chartConverge hε Metric.isOpen_ball,
    globalData_upper_chartConverge hε Metric.isOpen_ball⟩

/-- A concrete positive sequence of global Hamiltonian scales, extended by
zero at the compactification point. -/
def reciprocalParameter (p : OnePoint ℕ) : ℝ :=
  p.elim 0 (fun n ↦ 1/((n : ℝ)+1))

@[simp] theorem reciprocalParameter_infty : reciprocalParameter ∞=0 := rfl

@[simp] theorem reciprocalParameter_nat (n : ℕ) :
    reciprocalParameter n=1/((n : ℝ)+1) := rfl

/-- Every finite member gives the four positive-energy global model strips. -/
theorem reciprocalParameter_pos (n : ℕ) : 0<reciprocalParameter n := by
  rw [reciprocalParameter_nat]
  positivity

/-- The scalar convergence is a theorem for this explicit family. -/
theorem reciprocalParameter_tendsto :
    Tendsto (fun n : ℕ ↦ reciprocalParameter n) atTop (𝓝 (reciprocalParameter ∞)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- No analytic family-control hypothesis remains for this explicit sequence
of the literal global vertex data. -/
theorem reciprocal_globalData_chartConverge_both :
    HalfChartDataConvergeWithin trineProductForm
      (stripLowerJ (fun p ↦ globalData (reciprocalParameter p))) stripZero
      (stripLowerKt (fun p ↦ globalData (reciprocalParameter p)))
      (Metric.ball (0 : ℝ × ℝ) 1) ∧
    HalfChartDataConvergeWithin trineProductForm
      (stripUpperJ (fun p ↦ globalData (reciprocalParameter p))) stripZero
      (stripUpperKt (fun p ↦ globalData (reciprocalParameter p)))
      (Metric.ball (0 : ℝ × ℝ) 1) :=
  globalData_chartConverge_both reciprocalParameter_tendsto

end JainFirst.Pairwise.TrineAmbient
