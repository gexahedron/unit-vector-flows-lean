module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.Symbols

/-!
# Equality of physical coefficients

Use equality on a neighbourhood for the readout, since it is differentiated
also in the source directions. The two ambient fields are already pointwise
coefficients of the first-order operator.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.HomotopyFibreCoefficient

open JainFirst.Pairwise JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.ContinuationData
  NativeRelativeContinuationSection NativeRelativeContinuationSection.Coefficients
  NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => ℝ × ℝ
local notation "Jet(" X ")" => (X × (Point →L[ℝ] X))
local notation "Par(" C ")" => (ℝ × ℝ × (ℝ × C))
local notation "Pos(" F "," C ")" => (ℝ × ℝ × C × Jet(F))

variable {F E A C : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]

variable (q : Par(C) × (F × E) → A) (clock : F → Point)
  (J : ((ℝ × C) × Point) × A → A →L[ℝ] A)
  (XH : ((ℝ × C) × Point) × A → A)

local notation "Args" => (Pos(F,C) × (E × ℝ))

/-- Local comparison keeps both source derivatives, the frame and the
offset of the residual. -/
theorem match_symbols
    (hq : ContDiff ℝ ∞ q) (p p' : Par(C)) (k : Jet(F)) (x : E)
    (hg : (fun y ↦ q (p,y)) =ᶠ[𝓝 (k.1,x)] fun y ↦ q (p',y))
    (hj : ∀ a : A, (J ∘ translateSource) ((p,clock k.1),a) =
      (J ∘ translateSource) ((p',clock k.1),a))
    (hx : ∀ a : A, (XH ∘ translateSource) ((p,clock k.1),a) =
      (XH ∘ translateSource) ((p',clock k.1),a)) :
    jointPrincipal q clock (J ∘ translateSource) (p,k,x) =
      jointPrincipal q clock (J ∘ translateSource) (p',k,x) ∧
    jointZeroth q clock (J ∘ translateSource) (XH ∘ translateSource) (p,k,x) =
      jointZeroth q clock (J ∘ translateSource) (XH ∘ translateSource) (p',k,x) := by
  have hv : jointVertical q (p,k.1,x) = jointVertical q (p',k.1,x) := by
    rw [← vertical_atParameter q hq,← vertical_atParameter q hq]
    unfold NativeSelectedContinuationSection.vertical
    rw [hg.fderiv_eq]
  have hh (v : Point) : jointHorizontal q (p,k,x) v = jointHorizontal q (p',k,x) v := by
    rw [← horizontal_atParameter q hq,← horizontal_atParameter q hq]
    unfold horizontal featureValue
    change fderiv ℝ (fun y ↦ q (p,y)) (k.1,x) (k.2 v,0) =
      fderiv ℝ (fun y ↦ q (p',y)) (k.1,x) (k.2 v,0)
    rw [hg.fderiv_eq]
  have hqv : q (p,k.1,x) = q (p',k.1,x) := hg.eq_of_nhds
  simp only [jointPrincipal,jointZeroth,hv,hh,hqv,hj,hx,and_self]

end JainFirst.Unconditional.HomotopyFibreCoefficient
