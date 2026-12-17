module

public import JainFirst.Unconditional.ContinuationActualIndex.MeasuredTrace
public import JainFirst.Native.StripAnalysis.StripCanonicalRelativeIndex
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
public import JainFirst.Native.StripAnalysis.StripCompatibleComplexCoordinates

/-! Measure the same analytically normalized trace in one fixed Hermitian
coordinate system. This preserves the actual Fredholm index and produces
the native Euclidean capping model, not a choice of a new strip chart. -/

@[expose] public noncomputable section

open Complex Filter Function Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2250000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Y" n:max => EuclideanSpace ℂ (Fin n)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- On the normalized real trace, the same constant-principal completed
operator has a fixed Euclidean capping model, including the genuine
orthogonal end projections. The analytic and capping weights here are
both the internal comparison weight zero. -/
theorem exists_normalizedMeasuredZeroWeightModel {n : ℕ}
    (σ : SymplecticForm V) (J : AlmostComplexStructure V) (hComp : σ.Compatible J)
    (hn : Module.finrank ℝ V = 2 * (n+1))
    (P : Planes) (Q : Bool → Bool → Submodule ℝ V)
    (hP : ∀ b s, σ.IsLagrangian (P b s)) (hQ : ∀ d b, σ.IsLagrangian (Q d b))
    (hTrans : ∀ d, Disjoint (Q d false) (Q d true))
    (A : Bool → ℝ → Endo) (B : Bool → Bool → Endo)
    (hA : ∀ b, ContDiff ℝ ∞ (A b))
    (hRanges : ∀ b s, (A b s).range = P b s)
    (hEndRange : ∀ d b, (B d b).range = Q d b)
    (hB : ∀ d b x, B d b (B d b x) = B d b x)
    {r : ℝ} (hr : 0 < r)
    (hRate : ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖A b s - B d b‖ + ‖deriv (A b) s‖ ≤ C * Real.exp (-r * |s|))
    (hF : (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap 0 P 4).IsFredholm) :
    ∃ (e : V ≃L[ℝ] Y (n+1)) (Ω : SymplecticForm (Y (n+1))),
      let P' (b : Bool) (s : ℝ) := (P b s).map e.toLinearMap
      let Q' (d b : Bool) := (Q d b).map e.toLinearMap
      (∀ x y, (inner ℂ x y).im = Ω x y) ∧
      Ω.Compatible (AlmostComplexStructure.ofComplexModule (Y (n+1))) ∧
      (∀ x, e (J x) = Complex.I • e x) ∧
      (∀ x y, Ω (e x) (e y) = σ x y) ∧
      (∀ d b, Ω.IsLagrangian (Q' d b)) ∧
      (∀ d, Disjoint (Q' d false) (Q' d true)) ∧
      Nonempty (StripEuclideanEndModel Ω 0 P' Q') ∧
      (stripConstantPrincipal J.toLinearMap.toContinuousLinearMap 0 P 4).index =
        (stripConstantPrincipal (stripEuclideanPrincipal (n+1)) 0 P' 4).index := by
  obtain ⟨e,hJ,hArea⟩ := exists_compatible_euclidean_complex_equiv hComp hn
  let Ω := σ.transport e.toLinearEquiv
  let P' (b : Bool) (s : ℝ) := (P b s).map e.toLinearMap
  let Q' (d b : Bool) := (Q d b).map e.toLinearMap
  have hΩe (x y : V) : Ω (e x) (e y) = σ x y :=
    SymplecticForm.transport_apply_apply σ e.toLinearEquiv x y
  have hΩ (x y : Y (n+1)) : (inner ℂ x y).im = Ω x y := by
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    exact (hArea x y).trans (hΩe x y).symm
  have hJ' : J.transport e.toLinearEquiv = AlmostComplexStructure.ofComplexModule (Y (n+1)) := by
    apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.injective
    apply ContinuousLinearMap.ext
    intro z
    change (J.transport e.toLinearEquiv) z = (AlmostComplexStructure.ofComplexModule (Y (n+1))) z
    rw [AlmostComplexStructure.transport_apply,AlmostComplexStructure.ofComplexModule_apply]
    change e (J (e.symm z)) = Complex.I • z
    rw [hJ,e.apply_symm_apply]
  have hΩJ : Ω.Compatible (AlmostComplexStructure.ofComplexModule (Y (n+1))) := by
    rw [← hJ']
    exact hComp.transport e.toLinearEquiv
  have hP' (b : Bool) (s : ℝ) : Ω.IsLagrangian (P' b s) :=
    (hP b s).map_transport (e := e.toLinearEquiv)
  have hQ' (d b : Bool) : Ω.IsLagrangian (Q' d b) :=
    (hQ d b).map_transport (e := e.toLinearEquiv)
  have ht (d : Bool) : Disjoint (Q' d false) (Q' d true) := by
    refine Submodule.disjoint_def.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,he⟩ := hz
    obtain ⟨y,hy,he'⟩ := hz'
    have hxy : x = y := e.injective (he.trans he'.symm)
    have hx' : x ∈ Q d true := hxy.symm ▸ hy
    have hx0 := Submodule.disjoint_def.mp (hTrans d) x hx hx'
    rw [← he, hx0, map_zero]
  obtain ⟨hSmooth,hDecay⟩ := exists_normalizedMeasuredTraceProjection σ P Q hP hQ A B
    hA hRanges hEndRange hB hr hRate e
  have hEv : ∀ x, e (J.toLinearMap.toContinuousLinearMap x) =
      stripEuclideanPrincipal (n+1) (e x) := by
    intro x
    have hStd : stripEuclideanPrincipal (n+1) (e x) = Complex.I • e x := by
      change (AlmostComplexStructure.ofComplexModule (Y (n+1))) (e x) = _
      exact AlmostComplexStructure.ofComplexModule_apply (e x)
    rw [hStd]
    exact hJ x
  have hTransport := stripConstantPrincipal_properties_of_constantFibreEquiv e
    J.toLinearMap.toContinuousLinearMap (stripEuclideanPrincipal (n+1)) hEv 0 P 4
  let D : StripEuclideanEndModel Ω 0 P' Q' :=
    ⟨hP',hSmooth,r,hr,(fun b d ↦ by
      obtain ⟨C,hC,hEnd⟩ := hDecay d b
      exact ⟨C,hC.le,hEnd⟩),hTransport.1.mp hF⟩
  exact ⟨e,Ω,hΩ,hΩJ,hJ,hΩe,hQ',ht,⟨D⟩,hTransport.2.1.symm⟩

/-- Exact real rank of the native cylindrical state fibre; all compact
sphere factors and the physical planar factor are kept. -/
theorem continuationIndexNativeCylindricalFibre_finrank {D : Type} [Fintype D] :
    Module.finrank ℝ ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2))) = 2 * ((Fintype.card D + 2) + 1) := by
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex,
    finrank_euclideanSpace_fin, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ]
  omega

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.exists_normalizedMeasuredZeroWeightModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.exists_normalizedMeasuredZeroWeightModel

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.continuationIndexNativeCylindricalFibre_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.continuationIndexNativeCylindricalFibre_finrank
