module

public import JainFirst.Unconditional.StagePerturbation.Interfaces
public import JainFirst.Unconditional.OrdinaryStage.Selection
public import JainFirst.Unconditional.SelectedWeight.EndDecay
public import JainFirst.Floer.V4.PairExistence.ChordFlowLocalExactness
public import JainFirst.Floer.V4.PairExistence.FiniteFrozenCollars
public import JainFirst.Floer.V4.PairExistence.ChordEndChartRates
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordEndChartRates
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Frozen chord collars of the height stages and the escape of nonstationary strips

Manuscript tex 2615–2632 (proof of `lem:vertex`, without its symmetries): closed neighbourhoods `𝒦`
of the chords, each containing its chord point in its interior; a strip contained in `𝒦` lies in one
component, has the same chord point at both ends and zero energy by local exactness, hence is
stationary. So every nonstationary strip leaves `𝒦`.

Template: `exists_roundGraph_frozenCornerCollars` (`RoundGraphFrozenCollars.lean`). Differences for the
height stages of `OrdinaryStageFamily`:

* the collar contains the chord starts of the reference `mixedStageRoundData a` at **every** stage,
  because the class asks each height stage to be round near all these chord graphs; several stages
  may share a chord start, so the closed balls are indexed by the finite set of chord-start points,
  and the ball at a point lies in the end Darboux charts of every (stage, chord) starting there;
* the end Darboux charts are the general `exists_chordFlow_endDarbouxChart` for the native
  nondegenerate reference pair (vertex brane, stage brane) (`genericHeightAxes_nondegenerate`);
* the end decay is `exists_mixedStageCompatibleCore_memberUniform_C1` (node
  `mixed-regularity--selected-weight`), for every datum with the reference Hamiltonian and round
  neighbourhoods of the chord graphs of every stage, with charts chosen from the reference.

The escape holds for every such datum, in particular for every height stage of every member of the
class; no roundness on the collar is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.StagePerturbation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Wb" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Width" => Icc (0 : ℝ) 1
local notation "Sq" => Set.prod (univ : Set ℝ) Width
local notation "tail" b => (ite (b = true) (atBot : Filter ℝ) atTop)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

private theorem closedStrip_eq_sq : Floer.closedStrip = Sq := by
  ext z
  exact ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩

private theorem openStrip_eq_sq : Floer.openStrip = Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1) := by
  ext z
  exact ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩

/-- C¹ decay of a strip end in one chart centred at its end point gives arbitrarily small C¹ jets
in any other chart centred there (the step `centered_chart_smallJet_of_reference_pair` of the
template). -/
private theorem smallJet_of_endDecay {A : StripData σ} {s : Finset E}
    {input output : mixedStageChord G A s} (u : Strip A input output) (out : Bool)
    {ψ χ : PartialDiffeomorph Iₛ 𝓘(ℝ, Wb) Pt Wb ∞}
    (hψ : (if out then output else input).val chordStart ∈ ψ.source)
    (hzψ : ψ ((if out then output else input).val chordStart) = 0)
    (hχ : (if out then output else input).val chordStart ∈ χ.source)
    (hzχ : χ ((if out then output else input).val chordStart) = 0)
    {rate B : ℝ} (hr : 0 < rate) (hB : 0 < B)
    (hb : ∀ᶠ x in tail out, ∀ t ∈ Width, (v u) (x, t) ∈ ψ.source ∧
      ‖ψ ((v u) (x, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) Sq (x, t)‖ ≤ B * Real.exp (-rate * |x|))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in tail out, ∀ t ∈ Width,
      ‖χ ((v u) (x, t))‖ + ‖fderivWithin ℝ (χ ∘ (v u)) Sq (x, t)‖ < ε := by
  have huniq : UniqueDiffOn ℝ Sq := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have h0 : ∀ i ≤ (1 : ℕ), ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ x : ℝ in tail out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ i (ψ ∘ (v u)) Sq (x, t)‖ ≤ C' * Real.exp (-rate * |x|) := by
    intro i hi
    refine ⟨B, hB.le, hb.mono fun x hx t ht ↦ ?_⟩
    rcases i with _ | i
    · rw [norm_iteratedFDerivWithin_zero]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hx t ht).2
    · have hz : i = 0 := by omega
      subst i
      change ‖iteratedFDerivWithin ℝ 1 (ψ ∘ (v u)) Sq (x, t)‖ ≤ _
      rw [norm_iteratedFDerivWithin_one _ (huniq _ ⟨mem_univ _, ht⟩)]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hx t ht).2
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (v u) Sq := by
    rw [← closedStrip_eq_sq]
    exact (chordFlowStraightenedStrip hσ u).smooth
  have hlim := chordFlowStraightened_tendsto_end hσ u out
  obtain ⟨B₀, _, hb₀⟩ := exists_centered_stripEnd_chart_jet_le_exp hψ hχ hzψ hzχ hs out hlim
    hr (show Width ⊆ Width from Subset.rfl) 0 (fun i hi ↦ h0 i (hi.trans zero_le_one))
  obtain ⟨B₁, _, hb₁⟩ := exists_centered_stripEnd_chart_jet_le_exp hψ hχ hzψ hzχ hs out hlim
    hr (show Width ⊆ Width from Subset.rfl) 1 h0
  have habs : Tendsto (fun x : ℝ ↦ |x|) (tail out) atTop := by
    cases out
    · exact tendsto_abs_atTop_atTop
    · exact tendsto_abs_atBot_atTop
  have hlim₀ : Tendsto (fun x : ℝ ↦ (B₀ + B₁) * Real.exp (-rate * |x|)) (tail out) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).const_mul
        (B₀ + B₁)
  filter_upwards [hb₀, hb₁, hlim₀.eventually (gt_mem_nhds hε)] with x hx₀ hx₁ hε' t ht
  have h₀ := hx₀ t ht
  have h₁ := hx₁ t ht
  rw [norm_iteratedFDerivWithin_zero] at h₀
  rw [norm_iteratedFDerivWithin_one _ (huniq _ ⟨mem_univ _, ht⟩)] at h₁
  exact (add_le_add h₀ h₁).trans_lt (by rwa [← add_mul])

/-- End Darboux charts of the reference at every chord of every stage: a chart centred at the chord
start straightening the vertex brane to the boundary plane and the backward-moved stage brane to an
isotropic subspace, with the standard form. -/
private theorem exists_reference_endDarbouxChart {a : D → Vec3} (ha : GenericHeightAxes G φ a)
    (stage : Finset E) (g : mixedStageChord G (mixedStageRoundData a) stage) :
    ∃ (χ : PartialDiffeomorph Iₛ 𝓘(ℝ, Wb) Pt Wb ∞) (Q : Submodule ℝ Wb),
      g.val chordStart ∈ χ.source ∧ χ (g.val chordStart) = 0 ∧
      (stripEndSymplecticForm (Module.finrank ℝ (V → Fin 3 → ℝ))).IsIsotropic
        (boundaryPlane (Module.finrank ℝ (V → Fin 3 → ℝ))) ∧
      (stripEndSymplecticForm (Module.finrank ℝ (V → Fin 3 → ℝ))).IsIsotropic Q ∧
      χ.toOpenPartialHomeomorph.IsImage G.vertexConstraint
        (boundaryPlane (Module.finrank ℝ (V → Fin 3 → ℝ))) ∧
      χ.toOpenPartialHomeomorph.IsImage
        (chordFlow (mixedStageRoundData a) 0 1 ⁻¹' edgeStage stage) Q ∧
      ∀ y ∈ χ.source, ∀ x w : TangentSpace Iₛ y,
        (σ).eval₂ y x w = stripEndSymplecticForm (Module.finrank ℝ (V → Fin 3 → ℝ))
          (mfderiv Iₛ 𝓘(ℝ, Wb) χ y x) (mfderiv Iₛ 𝓘(ℝ, Wb) χ y w) := by
  have hc := exists_chordFlow_endDarbouxChart (mixedStageRoundData a) hσ
    (genericHeightAxes_nondegenerate G φ ha stage)
  rw [range_vertexBraneParam G φ, range_nativeStageParam stage] at hc
  obtain ⟨χ, Q, hx, hz, _, hI₀, hI₁, hL₀, hL₁, hform⟩ := hc g
  exact ⟨χ, Q, hx, hz, hI₀, hI₁, hL₀, hL₁, hform⟩

/-- **Frozen collars and escape.** For generic axes there is one closed set `U` containing in its
interior the start of every chord of the reference `mixedStageRoundData a` at every stage, such that
every nonstationary strip of every datum with the reference Hamiltonian and round neighbourhoods of the
chord graphs of every stage leaves `U` at a point of the open strip, in chord-flow-straightened
coordinates. -/
theorem exists_mixedStage_frozenCollars {a : D → Vec3} (ha : GenericHeightAxes G φ a) :
    ∃ U : Set Pt, FrozenCollars G a U ∧
      ∀ (A : StripData σ), A.hamiltonian = (mixedStageRoundData a).hamiltonian →
        (∀ stage : Finset E, MixedStageCompatibleCoreRoundEnds G A stage) →
        ∀ (s : Finset E) (input output : mixedStageChord G A s) (u : Strip A input output),
          u.Nonstationary → ∃ z ∈ Floer.openStrip, (v u) z ∉ U := by
  classical
  have hnd := genericHeightAxes_nondegenerate G φ ha
  have hfin := genericHeightAxes_finite G φ ha
  obtain ⟨γ, hγ, hDecay⟩ := exists_mixedStageCompatibleCore_memberUniform_C1 G φ a hnd hfin
  let Ix := Σ stage : Finset E, mixedStageChord G (mixedStageRoundData a) stage
  have : ∀ stage : Finset E, Finite (mixedStageChord G (mixedStageRoundData a) stage) := hfin
  have : Finite Ix := inferInstance
  choose χ Q hχ hzero hIso₀ hIso₁ hL₀ hL₁ hform using
    fun q : Ix ↦ exists_reference_endDarbouxChart G φ ha q.1 q.2
  let c : Ix → Pt := fun q ↦ q.2.val chordStart
  let Z := range c
  have : Finite Z := (finite_range c).to_subtype
  let Nb (z : Z) : Set Pt := ⋂ q : {q : Ix // c q = z.val}, (χ q.val).source
  have hNb (z : Z) : Nb z ∈ 𝓝 z.val := by
    refine Filter.iInter_mem.2 fun q ↦ ?_
    have hq : z.val ∈ (χ q.val).source := by
      have h := hχ q.val
      rwa [show (q.val).2.val chordStart = z.val from q.property] at h
    exact (χ q.val).open_source.mem_nhds hq
  obtain ⟨r, hr, hsrc, hdisj⟩ :=
    exists_finite_disjoint_closedBall_collars (Subtype.val : Z → Pt) Subtype.val_injective Nb hNb
  let K (z : Z) := closedBall z.val (r z)
  let U := ⋃ z, K z
  have hU : IsClosed U := isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall
  have hmemZ (q : Ix) : c q ∈ Z := mem_range_self q
  have hcentre (q : Ix) : c q ∈ K ⟨c q, hmemZ q⟩ := mem_closedBall_self (hr _).le
  refine ⟨U, ⟨hU, fun stage g ↦ ?_⟩, ?_⟩
  · let q : Ix := ⟨stage, g⟩
    exact interior_mono (subset_iUnion K ⟨c q, hmemZ q⟩)
      (ball_subset_interior_closedBall (mem_ball_self (hr _)))
  · intro A hH hRound s input output u hu
    by_contra hEscape
    push Not at hEscape
    have hm : MapsTo (v u) Floer.openStrip U := fun z hz ↦ hEscape z hz
    have hcl : closure Floer.openStrip = Sq := by
      rw [openStrip_eq_sq]
      change closure ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1
      rw [closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
    have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (v u) Sq := by
      rw [← closedStrip_eq_sq]
      exact (chordFlowStraightenedStrip hσ u).smooth
    have hmS : MapsTo (v u) Sq U := by
      have h := hm.closure_of_continuousOn (hcl.symm ▸ hs.continuousOn)
      rwa [hcl, hU.closure_eq] at h
    have hpre := (isPreconnected_univ (α := ℝ)).prod (convex_Icc (0 : ℝ) 1).isPreconnected
    have hne : ((v u) '' Sq).Nonempty :=
      ⟨(v u) (0, 0), ⟨(0, 0), ⟨mem_univ _, left_mem_Icc.mpr zero_le_one⟩, rfl⟩⟩
    obtain ⟨z, hz⟩ := exists_subset_of_preconnected_subset_finite_closed_union
      (hpre.image _ hs.continuousOn) hne K (fun _ ↦ isClosed_closedBall) hdisj hmS.image_subset
    have hvK : MapsTo (v u) Sq (K z) := fun w hw ↦ hz ⟨w, hw, rfl⟩
    let toRef (g : mixedStageChord G A s) : mixedStageChord G (mixedStageRoundData a) s :=
      ⟨g.val, by
        obtain ⟨h₀, h₁, hs', hv'⟩ := g.property
        refine ⟨h₀, h₁, hs', fun t ht ↦ ?_⟩
        simpa only [hH] using hv' t ht⟩
    have hend (out : Bool) : (if out then output else input).val chordStart = z.val := by
      let e := if out then output else input
      let q : Ix := ⟨s, toRef e⟩
      have : (tail out).NeBot := by
        cases out
        · exact atTop_neBot
        · exact atBot_neBot
      have : (𝓟 Width).NeBot := principal_neBot_iff.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩
      have hmem : e.val chordStart ∈ K z := by
        apply isClosed_closedBall.mem_of_tendsto (chordFlowStraightened_tendsto_end hσ u out)
        exact eventually_prod_principal_iff.mpr
          (Eventually.of_forall fun x t ht ↦ hvK (show (x, t) ∈ Sq from ⟨mem_univ _, ht⟩))
      by_contra hne
      have hzq : (⟨c q, hmemZ q⟩ : Z) ≠ z := fun h ↦ hne (congrArg Subtype.val h)
      exact Set.disjoint_left.1 (hdisj hzq) (hcentre q) hmem
    let qi : Ix := ⟨s, toRef input⟩
    have hci : c qi = z.val := hend false
    let ψ := χ qi
    have hsub : K z ⊆ ψ.source :=
      (hsrc z).trans (iInter_subset (fun q : {q : Ix // c q = z.val} ↦ (χ q.val).source) ⟨qi, hci⟩)
    have hends (out : Bool) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ x in tail out, ∀ t ∈ Width,
          ‖ψ ((v u) (x, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) Sq (x, t)‖ < ε := by
      have he : (if out then output else input).val chordStart = c qi := (hend out).trans hci.symm
      obtain ⟨ψd, hxd, hzd, hdec⟩ := hDecay A hH hRound s (if out then output else input) out
      have hdec' : ∃ B > (0 : ℝ), ∀ᶠ x in tail out, ∀ t ∈ Width, (v u) (x, t) ∈ ψd.source ∧
          ‖ψd ((v u) (x, t))‖ + ‖fderivWithin ℝ (ψd ∘ (v u)) Sq (x, t)‖ ≤
            B * Real.exp (-(γ / 2) * |x|) := by
        cases out
        · exact hdec output u (γ / 2) (half_pos hγ) (half_lt_self hγ)
        · exact hdec input u (γ / 2) (half_pos hγ) (half_lt_self hγ)
      obtain ⟨B, hB, hb⟩ := hdec'
      exact smallJet_of_endDecay G u out hxd hzd (by rw [he]; exact hχ qi)
        (by rw [he]; exact hzero qi) (half_pos hγ) hB hb ε hε
    have huo := hL₁ qi
    rw [← mixedStageCompatibleCore_chordFlow_eq a hH] at huo
    have hzE := chordFlowStrip_energy_eq_zero_of_closedDarboux_image hσ u ψ _ _ (Q qi)
      (hvK.mono_right hsub) (hL₀ qi) huo (hIso₀ qi) (hIso₁ qi) (hform qi) hends
    exact u.not_nonstationary_of_energy_eq_zero hzE hu

end JainFirst.Unconditional.StagePerturbation
