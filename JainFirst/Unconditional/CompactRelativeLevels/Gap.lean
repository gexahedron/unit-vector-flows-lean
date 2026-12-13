module

public import JainFirst.Unconditional.CompactRelativeLevels.Energy
public import JainFirst.Unconditional.MovingHomotopyLevels.Gap

public import JainFirst.Unconditional.MovingHomotopyLevels.Horizontal
public import JainFirst.Unconditional.ContinuationChordEnds.Families
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.StripCompactnessRescaling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A puncture pays from its source mass. Otherwise charge the nonstationary
autonomous limit, using the varying coefficient version of window convergence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactRelativeLevels

open MovingHomotopyLevels CompactHomotopyEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

open ContinuationChordEnds EquationPassage

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem varying_pay (hω : form.IsNondegenerate)
    {i : M → Y} (hi : Isometry i) (hiSmooth : ContMDiff I 𝓘(ℝ,Y) 1 i)
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n)) (a : ℕ → ℝ)
    {P : StripData form} (hEx : CoefficientLimit D a (ContinuationData.ofStripData P))
    {δ C χ B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hB : ∀ n, (u n).energy ≤ B)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in relativeBall z r, continuationDensity (D n) (u n).map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in relativeBall z r, continuationDensity (D n) (u n).map q))
    {K L₀ : Set M} {Z : Finset R2} {v : R2 → M}
    (h : Profile u K (δ/2) B id a (ContinuationData.ofStripData P) (fun _ ↦ L₀) Z v)
    (hχ : χ ≤ δ/2) (hGap : LimitGap P L₀ U K χ)
    {d : ℝ} (hd : 0 < d) (hp : ∀ᶠ n in atTop, d ≤ mass u n (a n)) :
    Pays u χ id a := by
  by_cases hZ : Z = ∅
  · subst Z
    obtain ⟨hInt,hPos,hM⟩ := varying_energy hω u a hEx hB h hd hp
    obtain ⟨_,hk,hval,⟨hs,_⟩,he,h₀,h₁⟩ := h
    simp only [Finset.coe_empty,compl_empty,inter_univ] at hk hval hs he h₀ h₁
    let f := v ∘ L
    have hr : realRead f = v := by
      funext q
      simp only [f,realRead,comp_apply,ContinuousLinearEquiv.apply_symm_apply]
    have hE (q : R2) (hq : q ∈ openStrip) : FloerEquationAt P f q := by
      unfold FloerEquationAt
      rw [hr]
      have hK := ofStripData_exactOnStripData P (univ : Set ℝ)
      have hH : (fun x ↦ (ContinuationData.ofStripData P).hamiltonian (q,x)) =
          fun x ↦ P.hamiltonian (q.2,x) :=
        funext fun x ↦ hK.hamiltonian q.1 (mem_univ _) q.2 x
      have hJ : (ContinuationData.ofStripData P).complexStructure.tangentEndomorphism (q,v q) =
          P.complexStructure.tangentEndomorphism (q.2,v q) :=
        hK.complexStructure q.1 (mem_univ _) q.2 (v q)
      have hh := he q hq
      rwa [continuationEquationAt_iff,hH,hJ] at hh
    have hnon := native_escaping_limit_density_ae_nonneg hE
    rw [hr] at hnon
    have hv : TendstoLocallyUniformlyOn
        (fun n z ↦ stripMap (u n).map (z + (a n,0))) v atTop closedStrip := by
      refine hval.congr fun n z _ ↦ ?_
      simp only [maps,id_eq,stripMap_compactStripShift]
      congr
      simp only [add_zero]
    obtain ⟨R,B',hB',hh⟩ := horizontal_finite hi hiSmooth hδ hC u a hEstimate hv hInt hnon
      (fun A hA hAS ↦ (hM A hA hAS).congr' (Eventually.of_forall fun n ↦
        shiftedContinuationWindow_integral (u n) (a n) A))
    have ht : NativeLimitHorizontalTail f := by
      unfold NativeLimitHorizontalTail
      rw [hr]
      exact ⟨R,B',1/16,hB',by norm_num,hh⟩
    have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
    have hF := hGap f (hs.comp hL.contMDiffOn (fun _ hz ↦ hz)) (fun _ hz ↦ hk hz)
      (fun z hz h0 ↦ h₀ (L z) hz h0) (fun z hz h1 ↦ h₁ (L z) hz h1) hE
      (by rw [hr]; exact hInt) ht (by rw [hr]; exact hPos)
    rw [hr] at hF
    exact pay_energy u hInt hF hM
  obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr hZ
  exact pay_concentration u hχ (h.1.2.2.1 z hz 1 zero_lt_one)

end JainFirst.Unconditional.CompactRelativeLevels
