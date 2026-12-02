module

public import JainFirst.Unconditional.Extraction.SmallEnergy.ComponentWindowData
public import JainFirst.Unconditional.Extraction.SmallEnergy.EquationHamiltonianConvergence
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryOneSided

/-! The open and one-sided analytic hypotheses for actual component coefficients. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Point" => (ℝ × ℝ)

private theorem tendstoContDiffAt_of_window_jets {A B : Type} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [LocallyCompactSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : Set A} (hT : IsOpen T) {f : OnePoint ℕ → A → B}
    (h₀ : ContDiffOn ℝ ∞ (f OnePoint.infty) T)
    (hj : ∀ r (K : Set A), K ⊆ T → IsCompact K →
      TendstoUniformlyOn (fun k : ℕ ↦ iteratedFDerivWithin ℝ r (f k) T)
        (iteratedFDerivWithin ℝ r (f OnePoint.infty) T) atTop K) (j : ℕ) {q : A} (hq : q ∈ T) :
    TendstoContDiffAt ℝ j (fun k : ℕ ↦ f k) (f OnePoint.infty) atTop q := by
  have hc (k : ℕ) : ContinuousOn (iteratedFDeriv ℝ k (f OnePoint.infty)) T :=
    (h₀.continuousOn_iteratedFDerivWithin (by simp) hT.uniqueDiffOn).congr
      (fun x hx ↦ (iteratedFDerivWithin_of_isOpen k hT hx).symm)
  refine (tendstoContDiffAt_iff_tendstoLocallyUniformlyOn hT (fun k _ ↦ hc k)).2 ?_ q hq
  intro k _
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hT]
  intro K hKT hK
  refine ((hj k K hKT hK).congr (Eventually.of_forall fun _ x hx ↦ ?_)).congr_right ?_
  · exact iteratedFDerivWithin_of_isOpen k hT (hKT hx)
  · exact fun x hx ↦ iteratedFDerivWithin_of_isOpen k hT (hKT hx)

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {L : O → Set M}

variable (D : FloerGeometry (form := form) L) (hω : form.IsNondegenerate)
    (hCons : V4.SeidelConsistency D) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) {π : Fin (n + 2) → Fin (m + 2)}
    (hφ : V4.ComponentLimit X Y ds d φ π) (g : ℂ → ℂ)

local notation "J" => componentWindowStructure D X Y ds d φ g
local notation "K" v:max => componentWindowHamiltonian D X Y ds d φ g v

include hω hCons hn hm hφ in
/-- All analytic chart hypotheses on a full window follow from stable component convergence. -/
theorem componentWindow_chartDataConverge {U W : Set Point}
    (hU : IsOpen U) (hWU : W ⊆ U)
    (hg : ∀ q ∈ U, ContDiffAt ℝ ∞ g (Complex.equivRealProdCLM.symm q))
    (hMap : MapsTo (g ∘ Complex.equivRealProdCLM.symm) U d.surface)
    (hφMap : ∀ k, MapsTo ((φ k).toFun ∘ g ∘ Complex.equivRealProdCLM.symm) U (ds k).surface) :
    ChartDataConverge form J (K stdComplexLineReal) (K stdComplexLineImag) U W := by
  intro α
  have hU₀ : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have hS := hU.prod (isOpen_extChartAt_target (I := I) α)
  obtain ⟨hJ, hJjet⟩ := componentWindowStructure_chart_jets D X Y ds d φ g
    hU₀ hg hMap hφMap hCons hn hm hφ α
  have hv v := componentWindowHamiltonian_chart_jets D X Y ds d φ g
    hU₀ hg hMap hφMap hCons hn hm hφ α v
  have hs v p := contDiffOn_hamiltonianVectorFieldInChartAt_of_chart form hω α hU₀ ((hv v).1 p)
  have hc v q (hq : q ∈ W ×ˢ (extChartAt I α).target) :=
    tendstoContDiffAt_hamiltonianVectorFieldInChartAt_of_chart form hω α hU
      (fun k : ℕ ↦ (hv v).1 k) ((hv v).1 OnePoint.infty) (fun r L hL hLS ↦ (hv v).2 r L hLS hL)
      2 (show q ∈ U ×ˢ (extChartAt I α).target from ⟨hWU hq.1, hq.2⟩)
  exact ⟨fun p ↦ (hJ p).of_le (by simp),
    fun p ↦ (hs stdComplexLineReal p).of_le (by simp),
    fun p ↦ (hs stdComplexLineImag p).of_le (by simp),
    fun q hq ↦ tendstoContDiffAt_of_window_jets hS
      (f := fun p ↦ Floer.almostComplexInChartAt I α (J p)) (hJ OnePoint.infty) hJjet
      2 ⟨hWU hq.1, hq.2⟩,
    hc stdComplexLineReal, hc stdComplexLineImag⟩

include hω hCons hn hm hφ in
/-- The selected component data meet the one-sided chart conditions up to the actual edge. -/
theorem componentWindow_halfChartDataConvergeWithin {U : Set Point} (hU : IsOpen U)
    (hg : ∀ q ∈ U ∩ upperHalf, ContDiffAt ℝ ∞ g (Complex.equivRealProdCLM.symm q))
    (hMap : MapsTo (g ∘ Complex.equivRealProdCLM.symm) (U ∩ upperHalf) d.surface)
    (hφMap : ∀ k, MapsTo ((φ k).toFun ∘ g ∘ Complex.equivRealProdCLM.symm)
      (U ∩ upperHalf) (ds k).surface) :
    HalfChartDataConvergeWithin form J (K stdComplexLineReal) (K stdComplexLineImag) U := by
  intro α
  have hU₀ : UniqueDiffOn ℝ (U ∩ upperHalf) := by
    rw [inter_comm]
    exact uniqueDiffOn_upperHalf.inter hU
  obtain ⟨hJ, hJjet⟩ := componentWindowStructure_chart_jets D X Y ds d φ g
    hU₀ hg hMap hφMap hCons hn hm hφ α
  have hv v := componentWindowHamiltonian_chart_jets D X Y ds d φ g
    hU₀ hg hMap hφMap hCons hn hm hφ α v
  have hs v p := contDiffOn_hamiltonianVectorFieldInChartAt_of_chart form hω α hU₀ ((hv v).1 p)
  have hc v r B hBS hB :=
    tendstoUniformlyOn_iteratedFDerivWithin_hamiltonianVectorFieldInChartAt form hω α
      hU₀ hB hBS (fun k : ℕ ↦ (hv v).1 k) ((hv v).1 OnePoint.infty)
      (fun j ↦ (hv v).2 j B hBS hB) r
  exact ⟨fun p ↦ (hJ p).of_le (by simp),
    fun p ↦ (hs stdComplexLineReal p).of_le (by simp),
    fun p ↦ (hs stdComplexLineImag p).of_le (by simp), fun k _ ↦ hJjet k,
    fun k _ ↦ hc stdComplexLineReal k, fun k _ ↦ hc stdComplexLineImag k⟩

end JainFirst.Unconditional.Extraction.SmallEnergy
