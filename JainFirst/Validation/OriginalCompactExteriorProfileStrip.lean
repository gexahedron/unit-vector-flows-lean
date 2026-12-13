module

public import JainFirst.Validation.OriginalCompactFiniteHeldCentralStrip
import all JainFirst.Validation.OriginalCompactFiniteHeldProfileEnergy
import all JainFirst.Unconditional.ContinuationRemovable.CylindricalLimitInputCore
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.ContinuationCore

/-!
# Complete a genuine exterior profile of a compact comparison

An exterior escape puts every fixed test point on the original A
collar. Read the physical density at its original shift off the marks.
No new extraction, index or energy conservation is needed to fill
the profile and to recover its two complete A paths.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open Floer Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData Pairwise.NativeRelativeContinuation
  StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationCentralSmallEnergy CompactHomotopySmallEnergy
  ContinuationRemovable ContinuationChordEnds ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

local notation "R2" => (ℝ × ℝ)

variable {E : Type} [Fintype E]

/-- The original profile on either exterior, with both rails and the
same exceptional set. Positive s reads the input i; negative s reads
the output o. The filled function reads the entire strip of that same
autonomous solution, also when the principal strip is stationary. -/
theorem compact_exterior_profile_strip
    {A B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters)
    {T : ℕ → ℝ} {low high : Set (Dart E → UnitSphere)}
    {x y : ℕ → C(ChordInterval,(Dart E → UnitSphere))}
    (u : ∀ n, ContinuationStrip (selectedCompactRelativeData Qf Qr bf br (T n) c)
      (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {δ K : ℝ} {Z : Finset R2} {v : R2 → Dart E → UnitSphere}
    (hs : Tendsto (fun n ↦ s n + T (σ n)) atTop atBot ∨
      Tendsto (fun n ↦ s n - T (σ n)) atTop atTop)
    (h : MovingHomotopyLevels.Profile
      (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
      (low := fun _ _ ↦ low) (U := high) (x := x) (y := y)
      u univ δ K σ s (ContinuationData.ofStripData A) (fun _ ↦ low) Z v)
    (hK : ∀ n, (u n).energy ≤ K)
    (hTnn : ∀ n, 0 ≤ T n)
    {L₀ L₁ : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    [L₀.model.Boundaryless] [IsManifold L₀.model ∞ L₀.carrier]
    [L₁.model.Boundaryless] [IsManifold L₁.model ∞ L₁.carrier]
    [CompactSpace L₀.carrier] [CompactSpace L₁.carrier]
    (hLag₀ : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      L₀.model L₀.embedding)
    (hLag₁ : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      L₁.model L₁.embedding)
    (hl : L₀.support = low) (hh : L₁.support = high)
    (hreg : EndpointRegime (sphereProductForm_isSymplectic (Dart E)) A L₀ L₁) :
    ∃ (i o : HamiltonianChord A low high) (w : Strip A i o),
      (∀ q ∈ Floer.closedStrip \ (Z : Set R2), stripMap w.map q = v q) ∧
      ∃ f : R2 → Dart E → UnitSphere,
        NativePunctureRemovalOutcome (ContinuationData.ofStripData A)
          (fun _ ↦ low) (fun _ ↦ high) univ Z v f ∧
        ∀ q ∈ Floer.closedStrip, stripMap w.map q = f q := by
  let D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c
  let D₀ := ContinuationData.ofStripData A
  have hcoeff : CoefficientLimit (D ∘ σ) s D₀ :=
    exterior_limit Qf Qr bf br c (T := T ∘ σ) (s := s) (fun n ↦ hTnn (σ n)) hs
  have hEnergy : IntegrableOn (localContinuationDensity D₀ v) Floer.closedStrip := by
    rw [localContinuationDensity_eq_native_limit]
    have hClose : MeasurableSet (Floer.closedStrip : Set R2) :=
      (isClosed_Icc.preimage continuous_snd).measurableSet
    have hZ : ∀ᵐ q : R2 ∂volume, q ∉ (Z : Set R2) :=
      measure_eq_zero_iff_ae_notMem.1 (Z.measure_zero volume)
    refine MovingHomotopyLevels.shifted_finite (D := D ∘ σ)
      (e := continuationLimitDensity D₀ v) (B := K)
      (x := x ∘ σ) (y := y ∘ σ) (low := fun _ _ ↦ low) (U := high)
      (fun n ↦ u (σ n)) s hClose subset_rfl ?_
      (Eventually.of_forall fun n ↦ hK (σ n))
    refine (ae_restrict_iff' hClose).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (S := Floer.closedStrip) subset_rfl,hZ]
      with q hq hz hqS
    exact held_profile_density_point (D := D) (D' := D₀) (low := low) (high := high)
      (x := x) (y := y) (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      u h hcoeff q (hq hqS) hz
  obtain ⟨hc,hm,_,hj,he,hlo,hhi⟩ := h
  have hin : NativePunctureRemovalInput D₀ (fun _ ↦ low) (fun _ ↦ high) univ Z v := by
    refine ⟨hc.1,isCompact_univ,hj.1,?_,?_,?_,hm,hEnergy⟩
    · intro q hq
      exact ContinuationRemovable.localContinuationEquation_of_complexLinear
        (D := D₀) (v := v) (z := q) (he q hq)
    · intro t htz
      exact hlo (t,0) ⟨⟨le_rfl,zero_le_one⟩,htz⟩ rfl
    · intro t htz
      exact hhi (t,1) ⟨⟨zero_le_one,le_rfl⟩,htz⟩ rfl
  have hc₀ := isClosed_support_of_compactCarrier L₀ hLag₀.isImmersion.contMDiff.continuous
  have hc₁ := isClosed_support_of_compactCarrier L₁ hLag₁.isImmersion.contMDiff.continuous
  obtain ⟨f,hFill⟩ := exists_fixed_compact_sphere_removal_outcome hLag₀ hLag₁ hl hh
    (by rw [← hl]; exact hc₀) (by rw [← hh]; exact hc₁) hin
  have hLLC := limitLevelsComplete_autonomous (sphereProductForm_isSymplectic (Dart E))
    (sphereProductInclusion_contMDiff (Dart E))
    (JainFirst.Unconditional.Extraction.SmallEnergy.sphereProductInclusion_isEmbedding (Dart E))
    hreg hc₀ hc₁ hl hh
  obtain ⟨o,i,w,hRead⟩ := complete_escaping_level hLLC hFill
  exact ⟨i,o,w,fun q hq ↦ (hRead q hq.1).trans (hFill.eq_off hq),f,hFill,hRead⟩

end JainFirst.Unconditional.CompactHomotopyEquationPassage

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.compact_exterior_profile_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.compact_exterior_profile_strip
