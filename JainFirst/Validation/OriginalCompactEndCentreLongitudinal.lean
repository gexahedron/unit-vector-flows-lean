module

public import JainFirst.Unconditional.CompactEndFrames.Pieces
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetNativeEndJets
public import JainFirst.Unconditional.MovingCompositionCoverage.Shift
import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import JainFirst.Analysis.StripExponentialLp
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import Mathlib.Tactic.Linarith

/-! The two signed compact-end preglues have L² longitudinal velocity.
Only the true exterior germs are used; a time-dependent end path has
vanishing longitudinal derivative but need not have vanishing first jet. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.NativeRelativeContinuationSection
  CompactCompositionError CompactCompositionInverse CompactEndResidual
  ContinuationEndJets ContinuationNearbyCoordinates HomotopyEndBreakingPreglue
  ContinuationBreakingFrames ContinuationBreakingPreglue
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096

variable {E : Type} [Fintype E] {R : RoundTrip E} {δ : ℝ}

local notation "Target" => (Dart E → UnitSphere)
local notation "Amb" => (Dart E → Vec3)
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

private theorem two_ends_longitudinal
    {x y : R.Outer} {a : C(ChordInterval,Target)}
    {K₁ K₂ : ContinuationData (sphereProductForm (Dart E))}
    {l₁ h₁ l₂ h₂ : ChordInterval → Set Target}
    (u : ContinuationStrip K₁ l₁ h₁ a y.val)
    (w : ContinuationStrip K₂ l₂ h₂ x.val a)
    (hδ : 0 ≤ δ) (hu : ContinuationStripFullEndJets u δ)
    (hw : ContinuationStripFullEndJets w δ)
    (R₁ R₂ l r : ℝ) (g : Point → Target)
    (hg : ContMDiffOn 𝓘(ℝ,Point) (sphereProductModel (Dart E)) ∞ g Floer.closedStrip)
    (hleft : ∀ z ∈ Floer.closedStrip, z.1 ≤ -l → g z = stripMap u.map (z + (R₁,0)))
    (hright : ∀ z ∈ Floer.closedStrip, r ≤ z.1 → g z = stripMap w.map (z - (R₂,0))) :
    MemLp (fun z ↦ fderiv ℝ (J ∘ g) z (1,0)) 2 ν := by
  let i := J
  obtain ⟨ru,hru,huEnd⟩ := ambientTailJets_of_continuationFullEndJets u hu i i.contMDiff
  obtain ⟨rw,hrw,hwEnd⟩ := ambientTailJets_of_continuationFullEndJets w hw i i.contMDiff
  let κ := min ru rw
  have hκ : 0 < κ := hδ.trans_lt (lt_min hru hrw)
  let f : Point → Amb := i ∘ g
  let gp : ℝ → Amb := fun t ↦ i (x.val (chordParameter t))
  let gn : ℝ → Amb := fun t ↦ i (y.val (chordParameter t))
  have hp : AmbientTailJets f (fun z ↦ gp z.2) false κ := by
    have h := (hwEnd false).longitudinal (-R₂) (by intro z; simp)
    apply AmbientTailJets.of_eventually_equal (h.mono_rate (min_le_right ru rw)) (a := r)
    intro z hz hza
    simp only [f, Function.comp_apply, hright z hz hza.le, sub_eq_add_neg, Prod.neg_mk, neg_zero]
  have hn : AmbientTailJets f (fun z ↦ gn z.2) true κ := by
    have h := (huEnd true).longitudinal R₁ (by intro z; simp)
    apply AmbientTailJets.of_eventually_equal (h.mono_rate (min_le_left ru rw)) (a := l)
    intro z hz hza
    exact congrArg i (hleft z hz hza.le)
  have hfs : ContDiffOn ℝ ∞ f Floer.closedStrip :=
    (i.contMDiff.comp_contMDiffOn hg).contDiffOn
  have hgp : DifferentiableOn ℝ gp (Icc 0 1) :=
    (i.contMDiff.comp_contMDiffOn x.property.2.2.1).contDiffOn.differentiableOn (by simp)
  have hgn : DifferentiableOn ℝ gn (Icc 0 1) :=
    (i.contMDiff.comp_contMDiffOn y.property.2.2.1).contDiffOn.differentiableOn (by simp)
  have hs : ContinuousOn (stripLongitudinal f) Floer.closedStrip :=
    (hfs.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply continuousOn_const
  have hfd : DifferentiableOn ℝ f Floer.closedStrip := hfs.differentiableOn (by simp)
  obtain ⟨C,N,_,_,hN⟩ := hn 1
  obtain ⟨D,T,_,_,hT⟩ := hp 1
  have hL : MemLp (stripLongitudinal f) 2 ν := by
    apply memLp_strip_of_exp_decay hs hκ (C := max C D) (R := max N T) ?_ 2
    intro z hz hfar
    rcases le_abs.1 hfar with h | h
    · rw [← stripLongitudinal_sub_snd_eq f gp hfd hgp hz]
      refine (norm_stripLongitudinal_le_firstJet _ hz).trans
        ((hT z hz ((le_max_right N T).trans h)).trans ?_)
      rw [neg_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right C D) (Real.exp_pos _).le
    · have h₁ : z.1 ≤ -N := by linarith [le_max_left N T]
      rw [← stripLongitudinal_sub_snd_eq f gn hfd hgn hz]
      refine (norm_stripLongitudinal_le_firstJet _ hz).trans ((hN z hz h₁).trans ?_)
      rw [neg_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left C D) (Real.exp_pos _).le
  apply MemLp.ae_eq ?_ hL
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  exact DFunLike.congr_fun (fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)) (1,0)

/-- Signed centres at each sufficiently large gluing length. Neither the
relative datum nor the constant in the L² bound is asserted uniform. -/
theorem eventually_preglue_longitudinal_two
    (m : NondegenerateEnd R.base R.lower R.upper) (e : Breaking R)
    (hδ : 0 ≤ δ) (hw : BaseWeight R δ) :
    ∀ᶠ l in atTop, MemLp (fun z ↦ fderiv ℝ (J ∘ stripMap (e.preglue m l)) z (1,0)) 2 ν := by
  obtain ⟨hj,hu⟩ := CompactEndResidual.jets hw
  cases e with
  | neg t ht i x y w u =>
    obtain ⟨N,_,hN⟩ := exists_negativeBreakingPreglueAt_of_tail
      (CompactCompositionError.coordinates m x) w u (|t|+2) (by positivity)
      (CompactEndResidual.tails R t).1
    filter_upwards [eventually_ge_atTop N] with l hl
    have hG := hN.at_length l hl
    refine two_ends_longitudinal (R := R) (x := i) (y := y) u.toContinuation w hδ (hu u) (hj w)
      l 0 (l/2+1) (-(l/2)+1) _ hG.smooth ?_ ?_
    · intro z hz h
      exact hG.beyond z hz (by linarith)
    · intro z hz h
      rw [show ((0,0) : Point) = 0 from rfl,sub_zero]
      exact hG.central z hz h
  | pos t ht o x y w u =>
    obtain ⟨N,_,hN⟩ := exists_positiveBreakingPreglueAt_of_tail
      (CompactCompositionError.coordinates m x) w u (|t|+2) (by positivity)
      (CompactEndResidual.tails R t).2
    filter_upwards [eventually_ge_atTop N] with l hl
    have hG := hN.at_length l hl
    refine two_ends_longitudinal (R := R) (x := y) (y := o) w u.toContinuation hδ (hj w) (hu u)
      0 l (1-l/2) (l/2+1) _ hG.smooth ?_ ?_
    · intro z hz h
      rw [show ((0,0) : Point) = 0 from rfl,add_zero]
      exact hG.central z hz (by linarith)
    · exact hG.beyond

end JainFirst.Unconditional.CompactEndCoverage

/-- info: 'JainFirst.Unconditional.CompactEndCoverage.eventually_preglue_longitudinal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactEndCoverage.eventually_preglue_longitudinal_two
