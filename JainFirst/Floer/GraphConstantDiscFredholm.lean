module

public import JainFirst.Floer.GraphConstantDiscLinearization
public import JainFirst.Floer.GraphDiscPiRegularity
public import JainFirst.Floer.GraphDiscRegroupRegularity
import all JainFirst.Floer.GraphConstantDiscLinearization
import all JainFirst.Floer.GraphDiscPiRegularity
import all JainFirst.Floer.GraphDiscRegroupRegularity
import all JainFirst.Floer.GraphDiscPiDomain
import all JainFirst.Floer.GraphDiscPiSection
import all JainFirst.Floer.RoundDiscProductConstantNative
import all JainFirst.Floer.RoundDiscProductConstantFredholm
import all JainFirst.Native.CompactDiscWeakCompletion

/-! The exact native constant-plane CR operator is a finite sum of
the scalar real-boundary operators in genuine linear coordinates. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped BigOperators ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

theorem graphDiscConstantDerivative_ae (P : ℂ → Submodule ℝ E)
    (A : E →L[ℝ] E) (x : W(P)) :
    graphDiscConstantDerivative P A x =ᵐ[μ]
      fun z ↦ (x.val z).2.2 - A ((x.val z).2.1) := by
  filter_upwards [Lp.coeFn_sub (graphDiscDyL P x) (A.compLpL p μ (graphDiscDxL P x)),
    A.coeFn_compLpL (graphDiscDxL P x), graphDiscDxL_ae P x, graphDiscDyL_ae P x]
      with z hs ha hx hy
  change (graphDiscDyL P x - A.compLpL p μ (graphDiscDxL P x)) z = _
  rw [hs, Pi.sub_apply, ha, hx, hy]

private theorem scalarConstantResidual_ae
    (x : CompactDiscW1p (p := p) roundDiscConstantPlanes) :
    compactDiscResidualL roundDiscConstantPlanes x =ᵐ[μ]
      fun z ↦ (x.val z).2.2 - Complex.I * (x.val z).2.1 := by
  exact (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))) -
    Complex.I • ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))).coeFn_compLpL x.val

section Coordinates

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "P₀" => graphDiscPiPlanes (fun _ : ι ↦ roundDiscConstantPlanes)

/-- The derivative of the same original native equation is conjugate
to the actual scalar real-boundary blocks. -/
theorem graphDiscConstantDerivative_regular {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq : 2 < q) (P : ℂ → Submodule ℝ E) (A : E →L[ℝ] E)
    (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P z)
    (hA : ∀ v i, R (A v) i = Complex.I * R v i) :
    (graphDiscConstantDerivative (p := (q : ℝ≥0∞)) P A).IsFredholm ∧
      (graphDiscConstantDerivative (p := (q : ℝ≥0∞)) P A).index = Fintype.card ι ∧
      Surjective (graphDiscConstantDerivative (p := (q : ℝ≥0∞)) P A) := by
  let D := graphDiscConstantDerivative (p := (q : ℝ≥0∞)) P A
  let Ds := compactDiscResidualL (p := (q : ℝ≥0∞)) roundDiscConstantPlanes
  let G₀ := realCompactDiscJetEquiv (p := (q : ℝ≥0∞)) R hP
  let G := G₀.trans (graphDiscPiDomainEquiv (p := (q : ℝ≥0∞))
    (fun _ : ι ↦ roundDiscConstantPlanes))
  let T₀ := graphDiscTargetEquiv (p := (q : ℝ≥0∞)) R μ
  let T := T₀.trans (graphDiscPiLpEquiv (ι := ι) (E := ℂ) (p := (q : ℝ≥0∞)) μ)
  let B := ContinuousLinearMap.piMap (fun _ : ι ↦ Ds)
  have hc : T.toContinuousLinearMap.comp D = B.comp G.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    funext i
    apply Lp.ext
    have hr := realCompactDiscJetEquiv_val R hP x
    have hraw₀ : (G₀ x).val =ᵐ[μ] fun z ↦ compactDiscRawSlotMap R.toContinuousLinearMap (x.val z) := by
      rw [hr]
      exact compactDiscRawSlotMapLp_ae _ _
    have hraw (i : ι) : (G x i).val =ᵐ[μ] fun z ↦
        (R (x.val z).1 i, R (x.val z).2.1 i, R (x.val z).2.2 i) := by
      have h := graphDiscPiDomainEquiv_val (fun _ : ι ↦ roundDiscConstantPlanes) (G₀ x) i
      change (G x i).val = _ at h
      rw [h]
      filter_upwards [compactDiscRawSlotMapLp_ae (ContinuousLinearMap.proj i) (G₀ x).val,
        hraw₀] with z hz hw
      rw [hz, hw]
      rfl
    filter_upwards [graphDiscPiLpSplitL_ae μ (T₀ (D x)) i,
      R.toContinuousLinearMap.coeFn_compLpL (D x), graphDiscConstantDerivative_ae P A x,
      scalarConstantResidual_ae (G x i), hraw i] with z ht hr hd hb hx
    change (graphDiscPiLpSplitL (ι := ι) (E := ℂ) (p := (q : ℝ≥0∞)) μ
      (T₀ (D x)) i : ℂ → ℂ) z = (Ds (G x i)) z
    rw [ht]
    change ((R.toContinuousLinearMap.compLpL (q : ℝ≥0∞) μ (D x) : ℂ → ι → ℂ) z) i = _
    rw [hr, hd, hb, hx]
    change R ((x.val z).2.2 - A (x.val z).2.1) i =
      R (x.val z).2.2 i - Complex.I * R (x.val z).2.1 i
    rw [R.map_sub]
    change R (x.val z).2.2 i - R (A (x.val z).2.1) i = _
    rw [hA]
  have he : D = T.symm.toContinuousLinearMap.comp (B.comp G.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro x
    apply T.injective
    have h := DFunLike.congr_fun hc x
    change T (D x) = B (G x) at h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      T.apply_symm_apply] using h
  have hscalar := roundDiscConstantResidual_regular hq
  let : CompleteSpace (CompactDiscW1p (p := (q : ℝ≥0∞)) roundDiscConstantPlanes) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨hb, hi, hs⟩ := graphDiscPiMap_regular (fun _ : ι ↦ Ds)
    (fun _ ↦ hscalar.1) (fun _ ↦ hscalar.2.2)
  change D.IsFredholm ∧ D.index = (Fintype.card ι : ℤ) ∧ Surjective D
  rw [he]
  refine ⟨(hb.comp_equiv G).equiv_comp T.symm, ?_,
    T.symm.surjective.comp (hs.comp G.surjective)⟩
  rw [ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv, hi]
  simp only [Ds, hscalar.2.1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Coordinates

end JainFirst.NativeInterface.V2
