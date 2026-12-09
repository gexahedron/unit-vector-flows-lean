module

public import JainFirst.Floer.GraphConstantDiscFredholm
public import JainFirst.Floer.GraphConstantDiscTube
import all JainFirst.Floer.GraphConstantDiscFredholm
import all JainFirst.Floer.GraphDiscPiDomain
import all JainFirst.Floer.GraphDiscPiSection
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Native.CompactDiscWeakCompletion

/-!
# Exact scalar coordinates for constant-disc evaluation

The original constant-plane source and its literal Cartesian derivative
are transported together. The formulas retain all three raw slots and
will identify the actual closed-disc trace of every kernel element.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "P₀" => graphDiscPiPlanes (fun _ : ι ↦ roundDiscConstantPlanes)
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) (fun _ : ℂ ↦ P)

/-- Read the exact native raw jet in scalar real-boundary coordinates. -/
def graphConstantDiscScalarEquiv (P : Submodule ℝ E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P) :
    W(P) ≃L[ℝ] (ι → CompactDiscW1p (p := p) roundDiscConstantPlanes) :=
  (realCompactDiscJetEquiv R hP).trans
    (graphDiscPiDomainEquiv (p := p) (fun _ : ι ↦ roundDiscConstantPlanes))

/-- The matching equivalence on the original Lp target. -/
def graphConstantDiscScalarTargetEquiv (R : E ≃L[ℝ] (ι → ℂ)) :
    Lp E p μ ≃L[ℝ] (ι → Lp ℂ p μ) :=
  (graphDiscTargetEquiv (p := p) R μ).trans
    (graphDiscPiLpEquiv (ι := ι) (E := ℂ) (p := p) μ)

/-- The scalar coordinates preserve the value and both Cartesian derivatives. -/
theorem graphConstantDiscScalarEquiv_raw (P : Submodule ℝ E)
    (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (x : W(P)) (i : ι) :
    (graphConstantDiscScalarEquiv P R hP x i).val =ᵐ[μ]
      fun z ↦ (R (x.val z).1 i, R (x.val z).2.1 i, R (x.val z).2.2 i) := by
  let G₀ := realCompactDiscJetEquiv (p := p) R hP
  have hraw₀ : (G₀ x).val =ᵐ[μ]
      fun z ↦ compactDiscRawSlotMap R.toContinuousLinearMap (x.val z) := by
    rw [realCompactDiscJetEquiv_val]
    exact compactDiscRawSlotMapLp_ae _ _
  have h := graphDiscPiDomainEquiv_val
    (fun _ : ι ↦ roundDiscConstantPlanes) (G₀ x) i
  change (graphConstantDiscScalarEquiv P R hP x i).val = _ at h
  rw [h]
  filter_upwards [compactDiscRawSlotMapLp_ae (ContinuousLinearMap.proj i) (G₀ x).val,
    hraw₀] with z hz hw
  rw [hz, hw]
  rfl

private theorem scalarResidual_ae
    (x : CompactDiscW1p (p := p) roundDiscConstantPlanes) :
    compactDiscResidualL roundDiscConstantPlanes x =ᵐ[μ]
      fun z ↦ (x.val z).2.2 - Complex.I * (x.val z).2.1 :=
  (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))) -
    Complex.I • ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))).coeFn_compLpL x.val

/-- The actual native derivative and original scalar blocks are conjugate
through the explicitly retained source and target maps. -/
theorem graphConstantDiscScalar_conjugacy (P : Submodule ℝ E)
    (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i) :
    (graphConstantDiscScalarTargetEquiv (p := p) R).toContinuousLinearMap.comp
        (graphDiscConstantDerivative (fun _ ↦ P) A) =
      (ContinuousLinearMap.piMap (fun _ : ι ↦
        compactDiscResidualL (p := p) roundDiscConstantPlanes)).comp
          (graphConstantDiscScalarEquiv (p := p) P R hP).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  funext i
  apply Lp.ext
  let D := graphDiscConstantDerivative (p := p) (fun _ ↦ P) A
  let T₀ := graphDiscTargetEquiv (p := p) R μ
  let G := graphConstantDiscScalarEquiv (p := p) P R hP
  filter_upwards [graphDiscPiLpSplitL_ae μ (T₀ (D x)) i,
    R.toContinuousLinearMap.coeFn_compLpL (D x),
    graphDiscConstantDerivative_ae (fun _ ↦ P) A x,
    scalarResidual_ae (G x i), graphConstantDiscScalarEquiv_raw P R hP x i]
      with z ht hr hd hb hx
  change (graphDiscPiLpSplitL (ι := ι) (E := ℂ) (p := p) μ
    (T₀ (D x)) i : ℂ → ℂ) z = (compactDiscResidualL roundDiscConstantPlanes (G x i)) z
  rw [ht]
  change ((R.toContinuousLinearMap.compLpL p μ (D x) : ℂ → ι → ℂ) z) i = _
  rw [hr, hd, hb, hx]
  change R ((x.val z).2.2 - A (x.val z).2.1) i =
    R (x.val z).2.2 i - Complex.I * R (x.val z).2.1 i
  rw [R.map_sub]
  change R (x.val z).2.2 i - R (A (x.val z).2.1) i = _
  rw [hA]

/-- A zero in the original kernel is exactly a zero in every scalar block. -/
theorem graphConstantDiscScalar_zero_iff (P : Submodule ℝ E)
    (A : E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i) (x : W(P)) :
    graphDiscConstantDerivative (fun _ ↦ P) A x = 0 ↔
      ∀ i, compactDiscResidualL roundDiscConstantPlanes
        (graphConstantDiscScalarEquiv P R hP x i) = 0 := by
  have hc := DFunLike.congr_fun (graphConstantDiscScalar_conjugacy (p := p) P A R hP hA) x
  let T := graphConstantDiscScalarTargetEquiv (p := p) R
  change T (graphDiscConstantDerivative (fun _ ↦ P) A x) =
    (fun i ↦ compactDiscResidualL roundDiscConstantPlanes
      (graphConstantDiscScalarEquiv P R hP x i)) at hc
  constructor
  · intro hx i
    rw [hx, map_zero] at hc
    exact (congrFun hc i).symm
  · intro hx
    apply T.injective
    rw [T.map_zero]
    exact hc.trans (funext hx)

end JainFirst.NativeInterface.V2
