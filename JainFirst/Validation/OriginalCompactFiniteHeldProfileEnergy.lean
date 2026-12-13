module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Finite
public import JainFirst.Unconditional.MovingHomotopyLevels.Charge
public import JainFirst.Unconditional.ContinuationRemovable.RemovalEnergy
import all JainFirst.Validation.OriginalCompactHeldProfileWindowMass
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.ContinuationCore

/-!
# Finite central profile: physical energy at the selected member

The central clock is zero and the neck lengths converge to the supplied
finite value. Use the same profile and the original source energy bound.
No puncture filling, end completion or equality of total masses is asserted.
-/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  Pairwise.NativeRelativeContinuation MovingHomotopyLevels
  ContinuationChordEnds ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

section Pointwise

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- At a single interior point outside the marks the actual shifted
density converges. Coefficient agreement is used only on that singleton. -/
private theorem held_profile_density_point (hω : form.IsNondegenerate)
    {D : ℕ → ContinuationData form} {low high K : Set M} {x y : ℕ → C(ChordInterval,M)}
    (u : ∀ n, ContinuationStrip (D n) (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    {δ B : ℝ} {σ : ℕ → ℕ} {s : ℕ → ℝ} {D' : ContinuationData form}
    {Z : Finset R2} {v : R2 → M}
    (h : MovingHomotopyLevels.Profile (D := D) (low := fun _ _ ↦ low) (U := high)
      (x := x) (y := y)
      u K δ B σ s D' (fun _ ↦ low) Z v)
    (hc : CoefficientLimit (D ∘ σ) s D')
    (q : R2) (hq : q ∈ openStrip) (hz : q ∉ (Z : Set R2)) :
    Tendsto (fun n ↦ continuationDensity (D (σ n)) (u (σ n)).map (q + (s n,0))) atTop
      (𝓝 (continuationLimitDensity D' v q)) := by
  classical
  obtain ⟨_,_,hval,⟨hs₀,hj₀⟩,_⟩ := h
  let V := (Z : Set R2)ᶜ
  let S := closedStrip ∩ V
  have hV : IsOpen V := Z.finite_toSet.isClosed.isOpen_compl
  let f := MovingHomotopyLevels.maps (D := D) (low := fun _ _ ↦ low) (U := high)
    (x := x) (y := y) u σ s
  have hf (n : ℕ) : ContMDiffOn IR I 1 (f n) closedStrip :=
    ((u (σ n)).compactStripShift_smooth (s n)).of_le (by simp)
  have hv : ContMDiffOn IR I 1 v (closedStrip ∩ V) := hs₀.of_le (by simp)
  have hj (p : M) : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (extChartAt I p ∘ f n) closedStrip)
      (fderivWithin ℝ (extChartAt I p ∘ v) closedStrip) atTop
      ((closedStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source) := by
    let T := continuousMultilinearCurryFin1 ℝ R2 E
    have heq (g : R2 → E) (q : R2) (hq : q ∈ closedStrip) :
        T (iteratedFDerivWithin ℝ 1 g closedStrip q) = fderivWithin ℝ g closedStrip q := by
      apply ContinuousLinearMap.ext
      intro z
      simp [T,iteratedFDerivWithin_one_apply (uniqueDiffOn_closedStrip q hq)]
    exact ((T.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hj₀ p 1)).congr
      (fun n q hq ↦ heq _ q hq.1.1)).congr_right (fun q hq ↦ heq _ q hq.1.1)
  obtain ⟨F,a,b,α,β,ha,hb,hA,h'⟩ := hc
  have heq : D' = (sourceShiftSmoothFamily F β).data α :=
    data_eq_of_agreesAt (fun z ↦ (h' z).trans (shifted_agrees F β α z).symm)
  rw [heq]
  have hqS : q ∈ S := ⟨Ioo_subset_Icc_self hq,hz⟩
  obtain ⟨_,hJ,hEq⟩ := compactFamily_window_density_joint hω F ha hb hV hf hv hval hj hqS
  have hcq : Tendsto (fun n : ℕ ↦ (n,q)) atTop (atTop ×ˢ 𝓝[S ∩ openStrip] q) :=
    tendsto_id.prodMk (tendsto_const_nhdsWithin ⟨hqS,hq⟩)
  rw [hEq hq] at hJ
  refine (hJ.comp hcq).congr' ?_
  filter_upwards [hA {q} isCompact_singleton] with n hn
  exact on_window (u (σ n)) (s n) hq
    ((hn q (mem_singleton q)).trans (shifted_agrees F (b n) (a n) q).symm)

end Pointwise

open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  CompactHomotopySmallEnergy ContinuationRemovable

variable {E : Type} [Fintype E]

/-- The finite-energy field of the native removal input, on both original
physical rails, before filling any of the prescribed exceptional points. -/
theorem finite_held_profile_energy
    {A B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters)
    {T : ℕ → ℝ} {low high : Set (Dart E → UnitSphere)}
    {x y : ℕ → C(ChordInterval,(Dart E → UnitSphere))}
    (u : ∀ n, ContinuationStrip (selectedCompactRelativeData Qf Qr bf br (T n) c)
      (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    {σ : ℕ → ℕ} {τ δ K : ℝ} {Z : Finset R2} {v : R2 → Dart E → UnitSphere}
    (hT : Tendsto (T ∘ σ) atTop (𝓝 τ))
    (h : MovingHomotopyLevels.Profile
      (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
      (low := fun _ _ ↦ low) (U := high) (x := x) (y := y)
      u univ δ K σ (fun _ ↦ 0) (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ low) Z v)
    (hK : ∀ n, (u n).energy ≤ K) :
    IntegrableOn (localContinuationDensity (selectedCompactRelativeData Qf Qr bf br τ c) v)
      Floer.closedStrip := by
  let D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c
  let D₀ := selectedCompactRelativeData Qf Qr bf br τ c
  have hc : CoefficientLimit (D ∘ σ) (fun _ ↦ 0) D₀ := by
    have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hlim := finite_limit Qf Qr bf br c hT h0
    rw [translated_zero] at hlim
    exact hlim
  rw [localContinuationDensity_eq_native_limit]
  have hClose : MeasurableSet (Floer.closedStrip : Set R2) :=
    (isClosed_Icc.preimage continuous_snd).measurableSet
  have hZ : ∀ᵐ q : R2 ∂volume, q ∉ (Z : Set R2) :=
    measure_eq_zero_iff_ae_notMem.1 (Z.measure_zero volume)
  refine MovingHomotopyLevels.shifted_finite (D := D ∘ σ)
    (e := continuationLimitDensity D₀ v) (B := K)
    (x := x ∘ σ) (y := y ∘ σ) (low := fun _ _ ↦ low) (U := high)
    (fun n ↦ u (σ n)) (fun _ ↦ 0) hClose subset_rfl ?_
    (Eventually.of_forall fun n ↦ hK (σ n))
  refine (ae_restrict_iff' hClose).2 ?_
  filter_upwards [closedStrip_ae_le_openStrip (S := Floer.closedStrip) subset_rfl,hZ]
    with q hq hz hqS
  exact held_profile_density_point (D := D) (D' := D₀) (low := low) (high := high)
    (x := x) (y := y) (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    u h hc q (hq hqS) hz

end JainFirst.Unconditional.CompactHomotopyEquationPassage

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_profile_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_profile_energy
