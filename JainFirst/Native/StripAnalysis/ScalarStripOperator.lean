module

public import JainFirst.Native.StripAnalysis.CRCoefficientCore
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic

/-! The native scalar strip operator, separated from mode-decay and geometric imports. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- Multiplication by the imaginary unit in the real normed complex fibre. -/
abbrev scalarStripComplexStructure : ℂ →L[ℝ] ℂ :=
  (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap.toContinuousLinearMap

local notation "J" => scalarStripComplexStructure

/-- The real line in the standard complex fibre. -/
abbrev scalarStripRealLine : Submodule ℝ ℂ := Submodule.span ℝ {(1 : ℂ)}

/-- The same real trace is imposed on both sides after unwinding the upper rotation. -/
abbrev scalarStripRealPlanes : Bool → ℝ → Submodule ℝ ℂ := fun _ _ ↦ scalarStripRealLine

theorem mem_scalarStripRealLine {v : ℂ} : v ∈ scalarStripRealLine ↔ v.im = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [Complex.real_smul]
  · intro hv
    refine ⟨v.re, ?_⟩
    apply Complex.ext <;> simp [Complex.real_smul, hv]

def scalarStripPotential (c : ℝ →ᵇ ℝ) (z : Point) : ℂ →L[ℝ] ℂ :=
  c z.1 • ContinuousLinearMap.id ℝ ℂ

theorem exists_scalarStripCoefficient (c : ℝ →ᵇ ℝ) :
    ∃ M : Lp (ℂ × ℂ × ℂ →L[ℝ] ℂ) ∞ ν, ∀ᵐ z ∂ν, ∀ q : ℂ × ℂ × ℂ,
      M z q = q.2.1 + J q.2.2 + c z.1 • q.1 := by
  apply exists_stripCRJetCoefficient_lp (fun _ ↦ J) (scalarStripPotential c)
    continuousOn_const ((c.continuous.comp continuous_fst).smul continuous_const).continuousOn
    (B := ‖J‖) (C := ‖c‖) (fun _ _ ↦ le_rfl)
  intro z _
  rw [scalarStripPotential, norm_smul, ContinuousLinearMap.norm_id, mul_one]
  exact c.norm_coe_le_norm z.1

/-- The exact weighted operator (\partial_s+i\partial_t+c(s)) on the completed real trace carrier. -/
def scalarStripOperator (c : ℝ →ᵇ ℝ) (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ scalarStripRealPlanes p →L[ℝ] StripLp (E := ℂ) p :=
  stripJetOperator δ scalarStripRealPlanes p (exists_scalarStripCoefficient c).choose

theorem scalarStripOperator_ae (c : ℝ →ᵇ ℝ) (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripW1p δ scalarStripRealPlanes p) :
    scalarStripOperator c δ p x =ᵐ[ν] fun z ↦ (x.val z).2.1 + Complex.I * (x.val z).2.2 +
      c z.1 • (x.val z).1 := by
  filter_upwards [stripJetOperator_ae δ scalarStripRealPlanes p
    (exists_scalarStripCoefficient c).choose x, (exists_scalarStripCoefficient c).choose_spec] with z hz hM
  refine hz.trans ((hM (x.val z)).trans ?_)
  rw [show J (x.val z).2.2 = Complex.I * (x.val z).2.2 from
    AlmostComplexStructure.ofComplexModule_apply (x.val z).2.2]

end JainFirst.Native.StripAnalysis
