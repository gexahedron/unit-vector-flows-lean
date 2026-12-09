module

public import JainFirst.Floer.GraphConstantDiscEvaluationKernel
public import Mathlib.Analysis.Normed.Operator.Banach
import all JainFirst.Floer.GraphConstantDiscEvaluationKernel
import all JainFirst.Floer.GraphDiscCoefficientResidual
import all JainFirst.Floer.GraphConstantDiscLinearization
import all JainFirst.NativeInterface.V2.Decorated

/-!
# Inverting the actual constant-disc derivative with its marked value

The marked evaluation is appended to the original Cartesian CR operator.
Its inverse is constructed from surjectivity of that operator and the
proved physical kernel identification. The retained kernel inverse
writes literal constant jets, which solve the actual nonlinear equation
for every coefficient field.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
  [FiniteDimensional ℝ C] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "P₀" => graphDiscPiPlanes (fun _ : ι ↦ roundDiscConstantPlanes)
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun _ : ℂ ↦ P)

/-- Write one physical tangent value as its actual native constant jet. -/
def graphConstantDiscConstantWrite (e : E ≃L[ℝ] C) (hq : 2 < q)
    (P : Submodule ℝ E) (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i) : P →L[ℝ] W(P) :=
  (graphDiscConstantDerivative (fun _ ↦ P) A).ker.subtypeL.comp
    (graphConstantDiscKernelEquiv e hq P A R hP hA).symm.toContinuousLinearMap

/-- The actual fixed boundary mark reads back the inserted constant exactly. -/
@[simp] theorem graphConstantDiscConstantWrite_mark (e : E ≃L[ℝ] C) (hq : 2 < q)
    (P : Submodule ℝ E) (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i) (c : P) :
    graphConstantDiscMarkedEvaluation e P hq
      (graphConstantDiscConstantWrite e hq P A R hP hA c) = c :=
  (graphConstantDiscKernelEquiv e hq P A R hP hA).apply_symm_apply c

/-- Every slot of the written completed vector is the literal constant jet. -/
theorem graphConstantDiscConstantWrite_raw (e : E ≃L[ℝ] C) (hq : 2 < q)
    (P : Submodule ℝ E) (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i) (c : P) :
    ((graphConstantDiscConstantWrite e hq P A R hP hA c).val : ℂ → E × E × E) =ᵐ[μ]
      jet (fun _ ↦ c.val) := by
  let x := (graphConstantDiscKernelEquiv e hq P A R hP hA).symm c
  obtain ⟨d, hd⟩ := graphConstantDiscKernel_exists_constant_raw hq P A R hP hA x
  have hv := graphConstantDiscValue_represented e P hq x.val contDiffOn_const hd
    (⟨1, by simp⟩ : K)
  have he : c.val = d.val :=
    (graphConstantDiscKernelEquiv_symm_value e hq P A R hP hA c ⟨1, by simp⟩).symm.trans hv
  change (x.val.val : ℂ → E × E × E) =ᵐ[μ] jet (fun _ ↦ c.val)
  simpa only [he] using hd

/-- Both Cartesian derivative slots of an inserted constant vanish in the
original Lp target. -/
theorem graphConstantDiscConstantWrite_slots (e : E ≃L[ℝ] C) (hq : 2 < q)
    (P : Submodule ℝ E) (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i) (c : P) :
    graphDiscDxL (fun _ ↦ P) (graphConstantDiscConstantWrite e hq P A R hP hA c) = 0 ∧
      graphDiscDyL (fun _ ↦ P) (graphConstantDiscConstantWrite e hq P A R hP hA c) = 0 := by
  let x := graphConstantDiscConstantWrite e hq P A R hP hA c
  have hx := graphConstantDiscConstantWrite_raw e hq P A R hP hA c
  constructor
  · apply Lp.ext
    filter_upwards [graphDiscDxL_ae (fun _ ↦ P) x, hx,
      Lp.coeFn_zero E (q : ℝ≥0∞) μ] with z hdx hr hz
    rw [hdx, hr, hz]
    simp [surfaceJet, compactDiscNorm]
  · apply Lp.ext
    filter_upwards [graphDiscDyL_ae (fun _ ↦ P) x, hx,
      Lp.coeFn_zero E (q : ℝ≥0∞) μ] with z hdy hr hz
    rw [hdy, hr, hz]
    simp [surfaceJet, compactDiscNorm]

/-- Literal constant jets solve the true nonlinear residual for every
coefficient field. No local recovery or regularity premise is used. -/
theorem graphConstantDiscConstantWrite_nonlinear_zero (e : E ≃L[ℝ] C) (hq : 2 < q)
    (P : Submodule ℝ E) (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i)
    (V : W(P) →L[ℝ] C(K, E)) (B : E → E →L[ℝ] E) (c : P) :
    graphDiscCoefficientResidual (fun _ ↦ P) V B
      (graphConstantDiscConstantWrite e hq P A R hP hA c) = 0 := by
  obtain ⟨hx, hy⟩ := graphConstantDiscConstantWrite_slots e hq P A R hP hA c
  simp only [graphDiscCoefficientResidual, hx, hy, map_zero, sub_zero]

/-- Appending the actual marked trace makes the genuine full derivative
bijective. Its state component remains the original Cartesian operator. -/
theorem graphConstantDiscMarkedDerivative_bijective (e : E ≃L[ℝ] C) (hq : 2 < q)
    (P : Submodule ℝ E) (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i) :
    Bijective ((graphDiscConstantDerivative (p := (q : ℝ≥0∞)) (fun _ ↦ P) A).prod
      (graphConstantDiscMarkedEvaluation e P hq)) := by
  let D := graphDiscConstantDerivative (p := (q : ℝ≥0∞)) (fun _ ↦ P) A
  let ev := graphConstantDiscMarkedEvaluation e P hq
  let W := graphConstantDiscConstantWrite e hq P A R hP hA
  let E₀ := graphConstantDiscKernelEquiv e hq P A R hP hA
  have hw (c : P) : D (W c) = 0 := (E₀.symm c).property
  constructor
  · intro x y he
    have heD : D x = D y := congrArg Prod.fst he
    have heV : ev x = ev y := congrArg Prod.snd he
    have hd : D (x - y) = 0 := by
      rw [map_sub, heD, sub_self]
    have hv : ev (x - y) = 0 := by
      rw [map_sub, heV, sub_self]
    have hk : (⟨x - y, hd⟩ : D.ker) = 0 := by
      apply E₀.injective
      rw [E₀.map_zero]
      exact hv
    exact sub_eq_zero.1 (congrArg Subtype.val hk)
  · rintro ⟨v, c⟩
    obtain ⟨x, hx⟩ := (graphDiscConstantDerivative_regular hq (fun _ ↦ P) A R hP hA).2.2 v
    refine ⟨x + W (c - ev x), Prod.ext ?_ ?_⟩
    · change D (x + W (c - ev x)) = v
      rw [map_add, hw, add_zero]
      exact hx
    · change ev (x + W (c - ev x)) = c
      rw [map_add]
      change ev x + graphConstantDiscMarkedEvaluation e P hq
        (graphConstantDiscConstantWrite e hq P A R hP hA (c - ev x)) = c
      rw [graphConstantDiscConstantWrite_mark]
      abel

end JainFirst.NativeInterface.V2
