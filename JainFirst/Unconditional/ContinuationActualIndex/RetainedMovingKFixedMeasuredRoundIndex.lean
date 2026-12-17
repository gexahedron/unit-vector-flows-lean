module

public import JainFirst.Unconditional.ContinuationActualIndex.MeasuredZeroModel
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKConstantRoundReference
public import JainFirst.Unconditional.ContinuationActualIndex.SelectedActualSplicedState

/-! The paired measured coordinates are the already fixed round
coordinates of the copied ends. Transport the same two original state
indices to those models, without another choice of frame or weight. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)
open JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] {n : ℕ}

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "H" => EuclideanSpace ℂ (Fin (n+1))
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- For the actual two state operators at their common original weight,
keep their same normalized traces and measure both fixed round models in
the coordinates provided by the copied-end comparison. The comparison
weight zero is internal only; no native index or signed end is replaced. -/
theorem retainedMovingK_pairedFixedMeasuredRound_index
    (δ : ℝ) (P : Bool → Bool → ℝ → Submodule ℝ Fibre)
    (L : (i : Bool) → StripW1p δ (P i) 4 →L[ℝ] StripLp (E := Fibre) 4)
    (Q : Bool → Bool → Bool → Submodule ℝ Fibre) (gain : Bool → ℝ)
    (σ : Bool → SymplecticForm Fibre)
    (Jmid Jround : Bool → AlmostComplexStructure Fibre)
    (hMid : ∀ i, (σ i).Compatible (Jmid i)) (hRound : ∀ i, (σ i).Compatible (Jround i))
    (e : Bool → Fibre ≃L[ℝ] H) (Ω : SymplecticForm H)
    (hArea : ∀ i x y, Ω (e i x) (e i y) = σ i x y)
    (hI : ∀ i x, e i (Jround i x) = Complex.I • e i x)
    (r : Bool → ℝ) (hr : ∀ i, 0 < r i)
    (Y : Bool → Bool → ℝ → Endo) (YE : Bool → Bool → Bool → Endo)
    (hYi : ∀ i b s w, Y i b s (Y i b s w) = Y i b s w)
    (hYEi : ∀ i d b w, YE i d b (YE i d b w) = YE i d b w)
    (hYs : ∀ i b, ContDiff ℝ ∞ (Y i b))
    (hRate : ∀ i d b, ∃ B > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Y i b s - YE i d b‖ + ‖deriv (Y i b) s‖ ≤ B * Real.exp (-r i * |s|)) :
    let P' (i : Bool) := continuationIndexNormalizedPlanes (P i) (gain false) (gain true)
    let Q' (i : Bool) := continuationIndexNormalizedEndPlanes (Q i) gain
    let Lmid (i : Bool) := stripConstantPrincipal (Jmid i).toLinearMap.toContinuousLinearMap 0 (P' i) 4
    (∀ i b s, (σ i).IsLagrangian (P' i b s)) →
    (∀ i d b, (σ i).IsLagrangian (Q' i d b)) →
    (∀ i d, Disjoint (Q' i d false) (Q' i d true)) →
    (∀ i b s, (Y i b s).range = P' i b s) →
    (∀ i d b, (YE i d b).range = Q' i d b) →
    (∀ i, (L i).IsFredholm ∧ (Lmid i).IsFredholm ∧ (L i).index = (Lmid i).index) →
    ∀ i, let N (b : Bool) (s : ℝ) := (P' i b s).map (e i).toLinearMap
      let Qm (d b : Bool) := (Q' i d b).map (e i).toLinearMap
      (∀ d b, Ω.IsLagrangian (Qm d b)) ∧
      (∀ d, Disjoint (Qm d false) (Qm d true)) ∧
      Nonempty (StripEuclideanEndModel Ω 0 N Qm) ∧
      (L i).IsFredholm ∧
      (L i).index = (stripConstantPrincipal (stripEuclideanPrincipal (n+1)) 0 N 4).index := by
  intro P' Q' Lmid hP hQ hDisj hY hYE hReduction i N Qm
  have hTransportForm : (σ i).transport (e i).toLinearEquiv = Ω := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨a,rfl⟩ := (e i).surjective x
    obtain ⟨b,rfl⟩ := (e i).surjective y
    change ((σ i).transport (e i).toLinearEquiv) (e i a) (e i b) = Ω (e i a) (e i b)
    exact (SymplecticForm.transport_apply_apply (σ i) (e i).toLinearEquiv a b).trans (hArea i a b).symm
  have hNLag (b : Bool) (s : ℝ) : Ω.IsLagrangian (N b s) := by
    have h := (hP i b s).map_transport (e := (e i).toLinearEquiv)
    rw [hTransportForm] at h
    exact h
  have hQmLag (d b : Bool) : Ω.IsLagrangian (Qm d b) := by
    have h := (hQ i d b).map_transport (e := (e i).toLinearEquiv)
    rw [hTransportForm] at h
    exact h
  have hQmDisj (d : Bool) : Disjoint (Qm d false) (Qm d true) :=
    Submodule.disjoint_map (e i).injective (hDisj i d)
  obtain ⟨hSmooth,hDecay⟩ := exists_normalizedMeasuredTraceProjection (σ i) (P' i) (Q' i)
    (hP i) (hQ i) (Y i) (YE i) (hYs i) (hY i) (hYE i) (hYEi i) (hr i) (hRate i) (e i)
  have hReference := constantPrincipal_index_eq_of_compatibleNormalizedTrace
    (σ i) (Jmid i) (Jround i) (hMid i) (hRound i) (P' i) (Q' i) (hP i) (hQ i) (hDisj i)
    (Y i) (YE i) (hY i) (hYE i) (hYi i) (hYEi i) (hYs i) (hr i) (hRate i)
  have hJstd (x : Fibre) : e i ((Jround i).toLinearMap.toContinuousLinearMap x) =
      stripEuclideanPrincipal (n+1) (e i x) := by
    have hStd : stripEuclideanPrincipal (n+1) (e i x) = Complex.I • e i x := by
      change (AlmostComplexStructure.ofComplexModule H) (e i x) = _
      exact AlmostComplexStructure.ofComplexModule_apply (e i x)
    rw [hStd]
    exact hI i x
  have hTransport := stripConstantPrincipal_properties_of_constantFibreEquiv (e i)
    (Jround i).toLinearMap.toContinuousLinearMap (stripEuclideanPrincipal (n+1)) hJstd 0 (P' i) 4
  let T : StripEuclideanEndModel Ω 0 N Qm :=
    ⟨hNLag,hSmooth,r i,hr i,(fun b d ↦ by
      obtain ⟨B,hB,h⟩ := hDecay d b
      exact ⟨B,hB.le,h⟩),hTransport.1.mp hReference.2.1⟩
  exact ⟨hQmLag,hQmDisj,⟨T⟩,(hReduction i).1,
    (hReduction i).2.2.trans (hReference.2.2.trans hTransport.2.1.symm)⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingK_pairedFixedMeasuredRound_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingK_pairedFixedMeasuredRound_index

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
