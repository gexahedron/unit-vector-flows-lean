module

public import JainFirst.Unconditional.MovingHomotopyLevels.Profile
public import JainFirst.Unconditional.MovingHomotopyLevels.Centres
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Models
public import JainFirst.Pairwise.NativeRelativeContinuationCompactCorrectionBound
public import JainFirst.Unconditional.MovingTransitionIntegral.Window
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Unconditional.MovingTransitionIntegral.Scalar
import all JainFirst.StripCompactnessRescaling
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.Tactic.Linarith

/-!
# The signed transition at the prescribed finite compact neck

Keep the actual Unit-clock extraction, fixed comparison members and
the given native completion of its unshifted profile. The sign is the
curvature contribution to E − A. Endpoint integrals of escaping levels
are not assigned to the central strip.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open JainFirst.Analysis Floer JainFirst.Unconditional.ContinuationData
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationCurvature
  CompactHomotopySmallEnergy MovingHomotopyLevels
  ContinuationEndWindowPassage Extraction.SmallEnergy ContinuationCentralEquationPassage
  JainFirst.NativeInterface.V2 StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 400000

local notation "R2" => (ℝ × ℝ)
variable {E : Type} [Fintype E]
local notation "Target" => (Dart E → UnitSphere)

/-- The single occupied finite centre, including τ = 0. Its full input
and output are held fixed, not identified with the outer source paths. -/
theorem finite_held_signed_transition_limit
    {A B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters)
    {T : ℕ → ℝ} {low high : Set Target} {x y : ℕ → C(ChordInterval,Target)}
    (u : ∀ n, ContinuationStrip (selectedCompactRelativeData Qf Qr bf br (T n) c)
      (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    {N : ℕ} {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}
    (F : Extra (fun (_ : Unit) (_ : ℕ) ↦ (0 : ℝ)) P N)
    {τ ε K : ℝ} {Z : Finset R2} {v : R2 → Target}
    (hTnn : ∀ n, 0 ≤ T n) (hT : Tendsto (T ∘ F.seq) atTop (𝓝 τ))
    (h : MovingHomotopyLevels.Profile
      (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
      (low := fun _ _ ↦ low) (U := high) (x := x) (y := y)
      u univ ε K F.seq (F.all (.inl ())) (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ low) Z v)
    (i o : HamiltonianChord A low high)
    (w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ low) (fun _ ↦ high) i.val o.val)
    (offZ : ∀ z ∈ Floer.closedStrip \ (Z : Set R2), stripMap w.map z = v z) :
    Tendsto (fun n ↦ -(∫ z in Floer.openStrip,
      (selectedCompactRelativeData Qf Qr bf br (T (F.seq n)) c).curvature z
        (stripMap (u (F.seq n)).map z))) atTop
      (𝓝 (-(∫ z in Floer.openStrip, (selectedCompactRelativeData Qf Qr bf br τ c).curvature z
        (stripMap w.map z)))) := by
  let : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : Vec3) 1)
  let D (a : ℝ) := selectedCompactRelativeData Qf Qr bf br a c
  have hD := Floer.ContinuationData.continuous_family_curvature (J := 𝓘(ℝ)) D
    ((selectedCompactRelativeData_fixedDirection_jointSmooth Qf Qr bf br c).of_le (by simp))
  obtain ⟨S, hS⟩ := hT.isCompact_insert_range.bddAbove
  have hcyl : ∀ a ∈ insert τ (range (T ∘ F.seq)), (D a).CylindricalEnds (S + 1)
      (fun t x ↦ A.hamiltonian (t,x)) (fun t x ↦ A.hamiltonian (t,x)) := by
    intro a ha
    have hle : a ≤ S := hS ha
    have hnn : 0 ≤ a := by
      rcases ha with rfl | ⟨n,rfl⟩
      · exact ge_of_tendsto hT (Eventually.of_forall fun n ↦ hTnn (F.seq n))
      · exact hTnn (F.seq n)
    have he := selectedCompactRelativeData_cylindricalEnds Qf Qr bf br c hnn
    exact ⟨fun s hs ↦ he.1 s (by linarith), fun s hs ↦ he.2 s (by linarith)⟩
  have ht : ∀ z ∈ Floer.closedStrip, z ∉ (Z : Set R2) →
      Tendsto (fun n ↦ stripMap (u (F.seq n)).map z) atTop (𝓝 (stripMap w.map z)) := by
    intro z hz hn
    rw [offZ z ⟨hz,hn⟩]
    have hm : z ∈ Floer.closedStrip ∩ (Z : Set R2)ᶜ := ⟨hz,hn⟩
    refine (h.2.2.1.tendsto_at hm).congr' (Eventually.of_forall fun n ↦ ?_)
    change stripMap (compactStripShift 0 (u (F.seq n)).map) z = stripMap (u (F.seq n)).map z
    rw [stripMap_compactStripShift]
    exact congrArg (stripMap (u (F.seq n)).map) (Prod.ext (add_zero z.1) rfl)
  let π₀ : C^∞⟮sphereProductModel (Dart E), Target; 𝓘(ℝ, R2), R2⟯ :=
    ⟨fun _ ↦ (0,0), contMDiff_const⟩
  let zc : ℝ → ℝ := fun _ ↦ 0
  have hs : ContDiff ℝ 1 zc := contDiff_const
  have hd : Continuous (fun p : ℝ × ℝ ↦ deriv zc p.2) := by
    simp only [zc, deriv_const]
    exact continuous_const
  have hterm := MovingTransitionIntegral.term_limit π₀ hs hs D (fun _ ↦ zc) hD hd hT
    (l := 0) (r := 0) hcyl (fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)
    (fun n ↦ stripMap (u (F.seq n)).map) (stripMap w.map)
    (fun n ↦ (u (F.seq n)).continuous_stripMap)
    isCompact_univ (fun _ _ _ ↦ mem_univ _) Z.finite_toSet ht
  simpa only [MovingTransitionIntegral.termAt, zc, deriv_const, zero_mul,
    integral_zero, zero_sub, D, Function.comp_apply] using! hterm

end JainFirst.Unconditional.CompactHomotopyEquationPassage

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_signed_transition_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_signed_transition_limit
