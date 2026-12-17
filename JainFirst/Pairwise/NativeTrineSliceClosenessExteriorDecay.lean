module

public import JainFirst.Pairwise.TrineSpatialNativeAmbientJets
public import JainFirst.Pairwise.TrineHeightChords
public import JainFirst.Pairwise.TrineSpatialHeightCommonWeight
public import JainFirst.NativeInterface.Ends
import all JainFirst.Native.BlockF2TraceBound
public import JainFirst.Native.StripAnalysis.DifferenceDecay
public import JainFirst.Floer.StripLongitudinalShift

/-!
The actual nearby strip and the shifted component share one full
exterior chord. Their first jets differ by an exponentially decaying
field on that end, at a rate above the original retained weight once
each strip's native end estimates are supplied. Matching the other
chord is not a premise.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "ι" => trineSpatialInclusion
local notation "Width" => Icc (0 : ℝ) 1

variable {D : StripData trineProductForm} {i o i' o' : HamiltonianChord D globalTrine globalEquators}

/-- Full native first-jet decay of the literal difference at their common
exterior chord, with no restriction on the other two chords. -/
theorem exists_trine_exterior_difference_firstJet_decay
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (u : Strip D i o) (w : Strip D i' o') (out : Bool)
    (hend : (if out then o else i) = (if out then o' else i'))
    {γ : ℝ} (hγ : 0 < γ) (hu : ExponentialChordAsymptotics D u γ)
    (hw : ExponentialChordAsymptotics D w γ) :
    let d (z : Point) := ι (stripMap w.map z) - ι (stripMap u.map z)
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ Floer.closedStrip,
      (if out then z.1 ≤ -R else R ≤ z.1) →
      ‖d z‖ + ‖fderivWithin ℝ d Floer.closedStrip z‖ ≤ C * Real.exp (-(γ * |z.1|)) := by
  let f := ι ∘ stripMap w.map
  let g := ι ∘ stripMap u.map
  let c (z : Point) := ι ((if out then o else i).val (chordParameter z.2))
  have hf : ContDiffOn ℝ ∞ f Floer.closedStrip :=
    (contMDiff_trineSpatialInclusion.comp_contMDiffOn w.smooth).contDiffOn
  have hg : ContDiffOn ℝ ∞ g Floer.closedStrip :=
    (contMDiff_trineSpatialInclusion.comp_contMDiffOn u.smooth).contDiffOn
  have hc : ContDiffOn ℝ ∞ c Floer.closedStrip := by
    have H := (contMDiff_trineSpatialInclusion.comp_contMDiffOn
      (if out then o else i).property.2.2.1).contDiffOn
    exact H.comp contDiffOn_snd (fun _ hz ↦ hz)
  let a (b : Bool) := globalArcEndPoint (trineHeightEndLabels ε hε hπ hH i o b).1
    (trineHeightEndLabels ε hε hπ hH i o b).2
  let a' (b : Bool) := globalArcEndPoint (trineHeightEndLabels ε hε hπ hH i' o' b).1
    (trineHeightEndLabels ε hε hπ hH i' o' b).2
  have hjU := exists_trineSpatialAmbientChordJets_of_decay u hγ hu a
    (trineHeightEndLabels_apply ε hε hπ hH i o)
  have hjW := exists_trineSpatialAmbientChordJets_of_decay w hγ hw a'
    (trineHeightEndLabels_apply ε hε hπ hH i' o')
  have hLocal (k : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ Floer.closedStrip,
      (if out then z.1 ≤ -R else R ≤ z.1) →
      ‖iteratedFDerivWithin ℝ k (f-g) Floer.closedStrip z‖ ≤ C * Real.exp (-(γ * |z.1|)) := by
    obtain ⟨C₀,R₀,hC₀,hR₀,h₀⟩ := hjU out k
    obtain ⟨C₁,R₁,hC₁,_,h₁⟩ := hjW out k
    refine ⟨C₀+C₁,max R₀ R₁,add_nonneg hC₀ hC₁,hR₀.trans (le_max_left _ _),?_⟩
    intro z hz hs
    have hs₀ : if out then z.1 ≤ -R₀ else R₀ ≤ z.1 := by
      cases out
      · exact (le_max_left _ _).trans hs
      · exact hs.trans (neg_le_neg (le_max_left _ _))
    have hs₁ : if out then z.1 ≤ -R₁ else R₁ ≤ z.1 := by
      cases out
      · exact (le_max_right _ _).trans hs
      · exact hs.trans (neg_le_neg (le_max_right _ _))
    have h₀' : ‖iteratedFDerivWithin ℝ k (g-c) Floer.closedStrip z‖ ≤
        C₀ * Real.exp (-(γ * |z.1|)) := by
      have hfun : g-c = (fun z : Point ↦ ι (stripMap u.map z) -
        ι ((if out then o else i).val (chordParameter z.2))) := rfl
      rw [hfun]
      simpa only [neg_mul,Prod.mk.eta] using h₀ z.1 z.2 hz hs₀
    have h₁' : ‖iteratedFDerivWithin ℝ k (f-c) Floer.closedStrip z‖ ≤
        C₁ * Real.exp (-(γ * |z.1|)) := by
      have hfun : f-c = (fun z : Point ↦ ι (stripMap w.map z) -
        ι ((if out then o else i).val (chordParameter z.2))) := rfl
      rw [hfun]
      simpa only [neg_mul,Prod.mk.eta,← hend] using h₁ z.1 z.2 hz hs₁
    have heq : f - g = (f - c) - (g - c) := by
      funext y
      simp only [Pi.sub_apply]
      abel
    rw [heq,iteratedFDerivWithin_sub_apply (i := k) (f := f-c) (g := g-c)
      (((hf.sub hc).of_le (by simp)) z hz) (((hg.sub hc).of_le (by simp)) z hz)
      uniqueDiffOn_closedStrip hz]
    exact ((norm_sub_le _ _).trans (add_le_add h₁' h₀')).trans_eq (by ring)
  obtain ⟨C₀,R₀,hC₀,hR₀,h₀⟩ := hLocal 0
  obtain ⟨C₁,R₁,hC₁,_,h₁⟩ := hLocal 1
  refine ⟨C₀+C₁,max R₀ R₁,add_nonneg hC₀ hC₁,hR₀.trans (le_max_left _ _),?_⟩
  intro z hz hs
  have hs₀ : if out then z.1 ≤ -R₀ else R₀ ≤ z.1 := by
    cases out
    · exact (le_max_left _ _).trans hs
    · exact hs.trans (neg_le_neg (le_max_left _ _))
  have hs₁ : if out then z.1 ≤ -R₁ else R₁ ≤ z.1 := by
    cases out
    · exact (le_max_right _ _).trans hs
    · exact hs.trans (neg_le_neg (le_max_right _ _))
  have e₀ := h₀ z hz hs₀
  have e₁ := h₁ z hz hs₁
  rw [norm_iteratedFDerivWithin_zero] at e₀
  rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_closedStrip z hz)] at e₁
  exact (add_le_add e₀ e₁).trans_eq (by simp only [add_mul])

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_exterior_difference_firstJet_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_exterior_difference_firstJet_decay
