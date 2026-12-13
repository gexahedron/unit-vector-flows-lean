module

public import JainFirst.Unconditional.MovingEndInverse.Center

/-! The cutoff maps in the original coordinates and weight, with the original trace planes. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


open JainFirst.Unconditional.MovingEndInverse


open JainFirst.Floer.V4 JainFirst.StripGluing

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Y" => StripLp (E := V) 4
local notation "W[" δ "," P "]" => StripW1p δ P 4

theorem shifted_splice_cutoffs [FiniteDimensional ℝ V]
    (δ : ℝ) (Q : ℝ → Planes) (S : ℝ → Symbol)
    (hS : ∀ R, ∀ᵐ z ∂ν, ∀ w : V, S R z (0,w,0) = w)
    (c : ℝ → ℝ) (a : ℝ → Fin 3 → ℝ)
    (ha : ∀ R i, c R + a R i = (![R,0,-R] : Fin 3 → ℝ) i)
    (X : Fin 3 → Planes) (A : Fin 3 → Symbol)
    (C : ∀ i, SplicePatch 0 (fun R ↦ shiftedStripPlanes (Q R) (c R))
      (fun R ↦ centeredSymbol (S R) δ (c R)) (X i) (A i) i)
    (hLocalDs : ∀ i, ∀ᵐ z ∂ν, ∀ w : V, A i z (0,w,0) = w) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∃ (b : ∀ i : Fin 3, StripFibreMap (shiftedStripPlanes (X i) (a R i)) (Q R))
        (d : ∀ i : Fin 3, StripFibreMap (Q R) (shiftedStripPlanes (X i) (a R i))),
        (∀ i, (b i).toFun = fun z ↦ threeStripSourceWeight R i (z.1 + -c R) •
          (C i).toWhole R (z+(-c R,0))) ∧
        (∀ i, (d i).toFun = fun z ↦ threeStripTargetWeight R i (z.1 + -c R) •
          (C i).fromWhole R (z+(-c R,0))) ∧
        (∀ᵐ z ∂ν, ∀ w : V, ∑ i, (b i).toFun z ((d i).toFun z w) = w) ∧
        (∀ i, ‖(b i).sourceMap 0 4‖ ≤ B₀ ∧ ‖(d i).targetMap 4‖ ≤ B₁) ∧
        (∀ i, ∀ᵐ z ∂ν,
          ‖(stripSmoothWeightSpliceSymbol (S R) δ z).comp
              (stripFibreJetField (b i).toFun z) -
            ((b i).toFun z).comp (A i (z+(a R i,0)))‖ ≤ ε) ∧
        (∀ i, ∀ᵐ z ∂ν,
          ‖(A i (z+(a R i,0))).comp (stripFibreJetField (d i).toFun z) -
            ((d i).toFun z).comp (stripSmoothWeightSpliceSymbol (S R) δ z)‖ ≤ ε) := by
  obtain ⟨B₀,B₁,h₀,h₁,h⟩ := splice_cutoffs 0 _ _
    (fun R ↦ centeredSymbol_ds (S R) δ (c R) (hS R)) X A C hLocalDs
  refine ⟨B₀,B₁,h₀,h₁,?_⟩
  intro ε hε
  filter_upwards [h ε hε] with R hR
  obtain ⟨u,v,hu,hv,hpart,hb,hf,hr⟩ := hR
  have he (i) := shift_twice (X i) (a R i) (c R) _ (ha R i)
  choose b hB hBn _ using fun i ↦ recenter_fibre 4 (shiftedStripPlanes (X i) (a R i))
    (Q R) (c R) (u i) (he i) rfl
  choose d hD _ hDn using fun i ↦ recenter_fibre 4 (Q R) (shiftedStripPlanes (X i) (a R i))
    (c R) (v i) rfl (he i)
  have hp := (measurePreserving_nativeStripShift (-c R)).quasiMeasurePreserving.tendsto_ae
  refine ⟨b,d,?_,?_,?_,fun i ↦ ⟨(hBn i).trans (hb i).1,(hDn i).trans (hb i).2⟩,?_,?_⟩
  · intro i
    rw [hB,hu]
    rfl
  · intro i
    rw [hD,hv]
    rfl
  · filter_upwards [hp.eventually hpart] with z hz w
    simp only [hB,hD]
    exact hz w
  · intro i
    filter_upwards [hp.eventually (hf i),centeredSymbol_back (S R) δ (c R)] with z hz hc
    rw [hB,shift_fibre_jet]
    rw [hc,shift_sum z _ _ _ (ha R i)] at hz
    exact hz
  · intro i
    filter_upwards [hp.eventually (hr i),centeredSymbol_back (S R) δ (c R)] with z hz hc
    rw [hD,shift_fibre_jet]
    rw [hc,shift_sum z _ _ _ (ha R i)] at hz
    exact hz

end JainFirst.Native.StripAnalysis
