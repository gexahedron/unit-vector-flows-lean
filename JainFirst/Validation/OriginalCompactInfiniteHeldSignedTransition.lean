module

public import JainFirst.Validation.OriginalCompactSelectedSignedCurvature
public import JainFirst.Unconditional.MovingHomotopyLevels.Profile
public import JainFirst.Unconditional.MovingHomotopyLevels.Region
public import JainFirst.Unconditional.MovingTransitionIntegral.Window
import all JainFirst.Unconditional.MovingHomotopyLevels.Centres
import all JainFirst.Unconditional.MovingTransitionIntegral.Split
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Unconditional.MovingTransitionIntegral.Scalar
import all JainFirst.StripCompactnessRescaling
import all JainFirst.NativeInterface.V2.Strips

/-!
# Both signed transitions on a single infinite compact extraction

The prescribed false clock carries the supplied A/B continuation at −T;
the true clock carries B/A at +T. Neither actual native strip is changed.
Their marked sets may differ. No condition on a middle limit is needed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open JainFirst.Analysis Floer JainFirst.Unconditional.ContinuationData
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationCurvature
  MovingHomotopyLevels
  ContinuationEndWindowPassage Extraction.SmallEnergy ContinuationCentralEquationPassage
  JainFirst.NativeInterface.V2 StripCompactness
open MovingTransitionIntegral (recenter recenter_continuous)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 400000

local notation "R2" => (ℝ × ℝ)
variable {E : Type} [Fintype E]
local notation "Target" => (Dart E → UnitSphere)

/-- Curvature contribution to E − A on the two original physical windows.
The input to the entering member and the output from the returning one
are B chords, not necessarily the same chord when autonomous levels intervene. -/
theorem infinite_held_signed_transition_limit
    {A B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters)
    {T : ℕ → ℝ} {low high : Set Target} {x y : ℕ → C(ChordInterval,Target)}
    (u : ∀ n, ContinuationStrip (selectedCompactRelativeData Qf Qr bf br (T n) c)
      (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    {N : ℕ} {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}
    (F : Extra (transition T) P N)
    {ε K : ℝ} {Zf Zr : Finset R2} {vf vr : R2 → Target}
    (hT : Tendsto (T ∘ F.seq) atTop atTop)
    (hf : MovingHomotopyLevels.Profile
      (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
      (low := fun _ _ ↦ low) (U := high) (x := x) (y := y)
      u univ ε K F.seq (F.all (.inl false)) (Qf.family.data bf) (fun _ ↦ low) Zf vf)
    (hr : MovingHomotopyLevels.Profile
      (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
      (low := fun _ _ ↦ low) (U := high) (x := x) (y := y)
      u univ ε K F.seq (F.all (.inl true)) (Qr.family.data br) (fun _ ↦ low) Zr vr)
    (iF : HamiltonianChord B low high) (oF : HamiltonianChord A low high)
    (Wf : ContinuationStrip (Qf.family.data bf) (fun _ ↦ low) (fun _ ↦ high) iF.val oF.val)
    (offF : ∀ z ∈ Floer.closedStrip \ (Zf : Set R2), stripMap Wf.map z = vf z)
    (iR : HamiltonianChord A low high) (oR : HamiltonianChord B low high)
    (Wr : ContinuationStrip (Qr.family.data br) (fun _ ↦ low) (fun _ ↦ high) iR.val oR.val)
    (offR : ∀ z ∈ Floer.closedStrip \ (Zr : Set R2), stripMap Wr.map z = vr z) :
    Tendsto (fun n ↦ -(∫ z in Floer.openStrip,
      (selectedCompactRelativeData Qf Qr bf br (T (F.seq n)) c).curvature z
        (stripMap (u (F.seq n)).map z))) atTop
      (𝓝 (-((∫ z in Floer.openStrip, (Qf.family.data bf).curvature z (stripMap Wf.map z)) +
            (∫ z in Floer.openStrip, (Qr.family.data br).curvature z (stripMap Wr.map z))))) := by
  let : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : Vec3) 1)
  let π₀ : C^∞⟮sphereProductModel (Dart E), Target; 𝓘(ℝ, R2), R2⟯ :=
    ⟨fun _ ↦ (0,0), contMDiff_const⟩
  let zc : ℝ → ℝ := fun _ ↦ 0
  have hs : ContDiff ℝ 1 zc := contDiff_const
  have hd : Continuous (fun p : ℝ × ℝ ↦ deriv zc p.2) := by
    simp only [zc, deriv_const]
    exact continuous_const
  let V (n : ℕ) := stripMap (u (F.seq n)).map
  have hV (n : ℕ) : Continuous (V n) := (u (F.seq n)).continuous_stripMap
  have one (b : Bool) (D : Floer.ContinuationData (sphereProductForm (Dart E)))
      {Hm Hp : ℝ → Target → ℝ} (hcyl : D.CylindricalEnds 1 Hm Hp)
      {Z : Finset R2} {v : R2 → Target}
      (h : MovingHomotopyLevels.Profile
        (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
        (low := fun _ _ ↦ low) (U := high) (x := x) (y := y)
        u univ ε K F.seq (F.all (.inl b)) D (fun _ ↦ low) Z v)
      {i o : C(ChordInterval,Target)}
      (W : ContinuationStrip D (fun _ ↦ low) (fun _ ↦ high) i o)
      (off : ∀ z ∈ Floer.closedStrip \ (Z : Set R2), stripMap W.map z = v z) :
      Tendsto (fun n ↦ ∫ z in Floer.openStrip,
        D.curvature z (recenter (V n) (transition T b (F.seq n)) z)) atTop
        (𝓝 (∫ z in Floer.openStrip, D.curvature z (stripMap W.map z))) := by
    have ht : ∀ z ∈ Floer.closedStrip, z ∉ (Z : Set R2) →
        Tendsto (fun n ↦ recenter (V n) (transition T b (F.seq n)) z)
          atTop (𝓝 (stripMap W.map z)) := by
      intro z hz hn
      rw [off z ⟨hz,hn⟩]
      have hm : z ∈ Floer.closedStrip ∩ (Z : Set R2)ᶜ := ⟨hz,hn⟩
      refine (h.2.2.1.tendsto_at hm).congr' (Eventually.of_forall fun n ↦ ?_)
      change stripMap (compactStripShift (transition T b (F.seq n)) (u (F.seq n)).map) z =
        stripMap (u (F.seq n)).map (z + (transition T b (F.seq n),0))
      rw [stripMap_compactStripShift]
      exact congrArg (stripMap (u (F.seq n)).map) (Prod.ext rfl (add_zero z.2).symm)
    have hD : Continuous (fun p : (ℝ × R2) × Target ↦ D.curvature p.1.2 p.2) :=
      D.continuous_curvature.comp (continuous_fst.snd.prodMk continuous_snd)
    have ha : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hterm := MovingTransitionIntegral.term_limit π₀ hs hs (fun _ ↦ D) (fun _ ↦ zc)
      hD hd ha (R := 1) (Hm := Hm) (Hp := Hp) (l := 0) (r := 0)
      (fun _ _ ↦ hcyl) (fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)
      (fun n ↦ recenter (V n) (transition T b (F.seq n))) (stripMap W.map)
      (fun n ↦ recenter_continuous (hV n) _)
      isCompact_univ (fun _ _ _ ↦ mem_univ _) Z.finite_toSet ht
    have hz (g : R2 → Target) :
        MovingTransitionIntegral.termAt π₀ zc zc zc D g =
          -(∫ z in Floer.openStrip, D.curvature z (g z)) := by
      delta MovingTransitionIntegral.termAt
      simp only [zc, deriv_const, zero_mul, integral_zero, zero_sub]
    simpa only [hz, neg_neg] using hterm.neg
  have hF := one false (Qf.family.data bf) (Qf.family.cylindricalEnds bf) hf Wf offF
  have hR := one true (Qr.family.data br) (Qr.family.cylindricalEnds br) hr Wr offR
  have hsum : Tendsto (fun n ↦
      (∫ z in Floer.openStrip, (Qf.family.data bf).curvature z (recenter (V n) (-(T (F.seq n))) z)) +
      (∫ z in Floer.openStrip, (Qr.family.data br).curvature z (recenter (V n) (T (F.seq n)) z)))
      atTop (𝓝 ((∫ z in Floer.openStrip, (Qf.family.data bf).curvature z (stripMap Wf.map z)) +
        (∫ z in Floer.openStrip, (Qr.family.data br).curvature z (stripMap Wr.map z)))) :=
    hF.add hR
  have hdef := selectedCompactRelativeData_window_defect_tendsto_zero Qf Qr bf br c hT V hV
  have htotal := (hdef.add hsum).neg
  rw [zero_add] at htotal
  refine htotal.congr' (Eventually.of_forall fun n ↦ ?_)
  exact congrArg (fun z : ℝ ↦ -z) (sub_add_cancel _ _)

end JainFirst.Unconditional.CompactHomotopyEquationPassage

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.infinite_held_signed_transition_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.infinite_held_signed_transition_limit
