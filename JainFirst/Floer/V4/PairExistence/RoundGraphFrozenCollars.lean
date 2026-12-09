module

public import JainFirst.Floer.V4.PairExistence.ChordFlowLocalExactness
public import JainFirst.Floer.V4.PairExistence.FiniteFrozenCollars
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordEndChartRates
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Fix one closed chord neighbourhood for all structures in the graph pair family. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "F" => sphereProductForm (Dart E)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "O" => Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "Fend" b:max => ite (b = true) (atBot : Filter ℝ) atTop
local notation "L" X:max => V2.decoratedLabels G X
local notation "R" => roundGraphHeightPairData G φ
local notation "C" P:max X:max Y:max => HamiltonianChord (I := Iₛ) (P X Y) (L X) (L Y)
local notation "W" X:max => BoundaryCoordinates (Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X)))
local notation "v" u:max => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

private theorem closedStrip_eq_product : closedStrip = S := by
  ext z
  exact ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩

private theorem openStrip_eq_product : openStrip = O := by
  ext z
  exact ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩

private def referenceChord
    (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (R X Y).hamiltonian)
    (X Y : Option V2.Label) (g : C pair X Y) : C R X Y := by
  refine ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ ?_⟩
  rw [← hH X Y]
  exact g.property.2.2.2 t ht

private theorem reference_flow
    (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (R X Y).hamiltonian)
    (X Y : Option V2.Label) : chordFlow (I := Iₛ) (pair X Y) = chordFlow (R X Y) := by
  unfold chordFlow chordVectorField
  rw [hH X Y]

private theorem centered_chart_smallJet_of_reference_pair
    (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (R X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair)
    (X Y : Option V2.Label) (input output : C pair X Y)
    (u : Strip (pair X Y) input output) (out : Bool)
    (χ : PartialDiffeomorph Iₛ 𝓘(ℝ, W X) Mₛ (W X) ∞)
    (hχ : (if out then output else input).val chordStart ∈ χ.source)
    (hzχ : χ ((if out then output else input).val chordStart) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in Fend out, ∀ t ∈ T,
      ‖χ ((v u) (s, t))‖ + ‖fderivWithin ℝ (χ ∘ (v u)) S (s, t)‖ < ε := by
  let g := if out then output else input
  obtain ⟨ψ, hψ, hzψ, γ, hγ, hdec⟩ := exists_roundGraphRelativePair_commonEndC1
    G φ pair hH hRound X Y g out
  let rate : ℝ := γ / 2
  have hr : 0 < rate := half_pos hγ
  have hrg : rate < γ := half_lt_self hγ
  have hdec' : ∃ B > 0, ∀ᶠ s : ℝ in Fend out, ∀ t ∈ T,
      (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
        ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
    cases out
    · exact hdec output u rate hr hrg
    · exact hdec input u rate hr hrg
  obtain ⟨B, hB, hb⟩ := hdec'
  have huniq : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have h0 : ∀ i ≤ (1 : ℕ), ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ s : ℝ in Fend out, ∀ t ∈ T,
      ‖iteratedFDerivWithin ℝ i (ψ ∘ (v u)) S (s, t)‖ ≤ C' * Real.exp (-rate * |s|) := by
    intro i hi
    refine ⟨B, hB.le, hb.mono fun s hs t ht ↦ ?_⟩
    rcases i with _ | i
    · rw [norm_iteratedFDerivWithin_zero]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht).2
    · have hz : i = 0 := by omega
      subst i
      change ‖iteratedFDerivWithin ℝ 1 (ψ ∘ (v u)) S (s, t)‖ ≤ _
      rw [norm_iteratedFDerivWithin_one _ (huniq _ ⟨mem_univ _, ht⟩)]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht).2
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (v u) S := by
    rw [← closedStrip_eq_product]
    exact (chordFlowStraightenedStrip hσ u).smooth
  have hlim := chordFlowStraightened_tendsto_end hσ u out
  obtain ⟨B₀, _, hb₀⟩ := exists_centered_stripEnd_chart_jet_le_exp hψ hχ hzψ hzχ hs out hlim
    hr (show T ⊆ T from Subset.rfl) 0 (fun i hi ↦ h0 i (hi.trans zero_le_one))
  obtain ⟨B₁, _, hb₁⟩ := exists_centered_stripEnd_chart_jet_le_exp hψ hχ hzψ hzχ hs out hlim
    hr (show T ⊆ T from Subset.rfl) 1 h0
  have habs : Tendsto (fun s : ℝ ↦ |s|) (Fend out) atTop := by
    cases out
    · exact tendsto_abs_atTop_atTop
    · exact tendsto_abs_atBot_atTop
  have hlim₀ : Tendsto (fun s : ℝ ↦ (B₀ + B₁) * Real.exp (-rate * |s|)) (Fend out) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).const_mul
        (B₀ + B₁)
  filter_upwards [hb₀, hb₁, hlim₀.eventually (gt_mem_nhds hε)] with s hs₀ hs₁ hε' t ht
  have h₀ := hs₀ t ht
  have h₁ := hs₁ t ht
  rw [norm_iteratedFDerivWithin_zero] at h₀
  rw [norm_iteratedFDerivWithin_one _ (huniq _ ⟨mem_univ _, ht⟩)] at h₁
  exact (add_le_add h₀ h₁).trans_lt (by rwa [← add_mul])

private theorem exists_height_reference_endDarbouxChart (X Y : Option V2.Label)
    (g : C R X Y) :
    let n := Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X))
    ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W X) Mₛ (W X) ∞) (Q : Submodule ℝ (W X)),
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      (stripEndSymplecticForm n).IsIsotropic (boundaryPlane n) ∧
      (stripEndSymplecticForm n).IsIsotropic Q ∧
      ψ.toOpenPartialHomeomorph.IsImage (L X) (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow (R X Y) 0 1 ⁻¹' L Y) Q ∧
      ∀ y ∈ ψ.source, ∀ a b : TangentSpace Iₛ y,
        (F).eval₂ y a b = stripEndSymplecticForm n
          (mfderiv Iₛ 𝓘(ℝ, W X) ψ y a) (mfderiv Iₛ 𝓘(ℝ, W X) ψ y b) := by
  let P := R X Y
  let j₀ := decoratedBraneParam G φ (V2.decoration X)
  let j₁ := decoratedBraneParam G φ (V2.decoration Y)
  have hnd := (decorated_nativeNondegenerate_iff G φ P (V2.decoration X) (V2.decoration Y)).1
    (roundGraphHeightPairData_nativeNondegenerate G φ X Y)
  have h₀ : range j₀ = L X := range_decoratedBraneParam G φ (V2.decoration X)
  have h₁ : range j₁ = L Y := range_decoratedBraneParam G φ (V2.decoration Y)
  let g' : HamiltonianChord P (range j₀) (range j₁) :=
    ⟨g.val, h₀.symm ▸ g.property.1, h₁.symm ▸ g.property.2.1, g.property.2.2⟩
  obtain ⟨ψ, Q, hx, hz, _, hI₀, hI₁, hL₀, hL₁, hform⟩ :=
    exists_chordFlow_endDarbouxChart P hσ hnd g'
  rw [h₀] at hL₀
  rw [h₁] at hL₁
  exact ⟨ψ, Q, hx, hz, hI₀, hI₁, hL₀, hL₁, hform⟩

/-- The closed frozen target regions can be fixed from the height data before
choosing the interior complex structures. Every actual nonstationary strip of every
allowed relative pair leaves its region in the open strip, in height-flow coordinates. -/
theorem exists_roundGraph_frozenCornerCollars :
    ∃ U : Option V2.Label → Option V2.Label → Set Mₛ,
      (∀ X Y, IsClosed (U X Y)) ∧
      (∀ X Y (g : C R X Y), g.val chordStart ∈ interior (U X Y)) ∧
      ∀ (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) F),
        (∀ X Y, (pair X Y).hamiltonian = (R X Y).hamiltonian) →
        RoundGraphChordGraphNeighborhoods G pair →
        ∀ (X Y : Option V2.Label) (input output : C pair X Y)
          (u : Strip (pair X Y) input output), u.Nonstationary →
          ∃ z ∈ openStrip, (v u) z ∉ U X Y := by
  classical
  let : ∀ X Y : Option V2.Label, Fintype (C R X Y) := roundGraphHeightPairGenerators G φ
  choose χ Q hχ hzero hIso₀ hIso₁ hL₀ hL₁ hform using
    exists_height_reference_endDarbouxChart G φ
  let c (X Y : Option V2.Label) (g : C R X Y) := g.val chordStart
  have hC (X Y : Option V2.Label) :=
    exists_finite_disjoint_closedBall_collars (c X Y)
      (chord_initial_injective (R X Y) (hσ).isNondegenerate)
      (fun g ↦ (χ X Y g).source) (fun g ↦ (χ X Y g).open_source.mem_nhds (hχ X Y g))
  choose r hr hsrc hdisj using hC
  let K (X Y : Option V2.Label) (g : C R X Y) := closedBall (c X Y g) (r X Y g)
  let U (X Y : Option V2.Label) := ⋃ g, K X Y g
  have hU (X Y : Option V2.Label) : IsClosed (U X Y) :=
    isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall
  refine ⟨U, hU, ?_, ?_⟩
  · intro X Y g
    exact interior_mono (subset_iUnion (K X Y) g) (ball_subset_interior_closedBall (mem_ball_self (hr X Y g)))
  · intro pair hH hRound X Y input output u hu
    by_contra hEscape
    push Not at hEscape
    have hm : MapsTo (v u) openStrip (U X Y) := fun z hz ↦ hEscape z hz
    have hcl : closure openStrip = S := by
      rw [openStrip_eq_product]
      change closure ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1
      rw [closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
    have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (v u) S := by
      rw [← closedStrip_eq_product]
      exact (chordFlowStraightenedStrip hσ u).smooth
    have hmS : MapsTo (v u) S (U X Y) := by
      have h := hm.closure_of_continuousOn (hcl.symm ▸ hs.continuousOn)
      rwa [hcl, (hU X Y).closure_eq] at h
    have hpre := (isPreconnected_univ (α := ℝ)).prod (convex_Icc (0 : ℝ) 1).isPreconnected
    have hne : ((v u) '' S).Nonempty :=
      ⟨(v u) (0, 0), ⟨(0, 0), ⟨mem_univ _, left_mem_Icc.mpr zero_le_one⟩, rfl⟩⟩
    obtain ⟨g, hg⟩ := exists_subset_of_preconnected_subset_finite_closed_union
      (hpre.image _ hs.continuousOn) hne (K X Y) (fun _ ↦ isClosed_closedBall)
      (hdisj X Y) (hmS.image_subset)
    have hvK : MapsTo (v u) S (K X Y g) := fun z hz ↦ hg ⟨z, hz, rfl⟩
    have hend (out : Bool) :
        referenceChord G φ pair hH X Y (if out then output else input) = g := by
      let e := if out then output else input
      have : (Fend out).NeBot := by
        cases out
        · exact atTop_neBot
        · exact atBot_neBot
      have : (𝓟 T).NeBot := principal_neBot_iff.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩
      have hmem : c X Y (referenceChord G φ pair hH X Y e) ∈ K X Y g := by
        apply isClosed_closedBall.mem_of_tendsto (chordFlowStraightened_tendsto_end hσ u out)
        exact eventually_prod_principal_iff.mpr
          (Eventually.of_forall fun s t ht ↦ hvK (show (s, t) ∈ S from ⟨mem_univ _, ht⟩))
      by_contra hne
      exact Set.disjoint_left.1 (hdisj X Y hne) (mem_closedBall_self (hr X Y _).le) hmem
    let ψ := χ X Y g
    have hends (out : Bool) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ s : ℝ in Fend out, ∀ t ∈ T,
          ‖ψ ((v u) (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ < ε := by
      have he : (if out then output else input).val chordStart = g.val chordStart :=
        congrArg (fun e : C R X Y ↦ e.val chordStart) (hend out)
      exact centered_chart_smallJet_of_reference_pair G φ pair hH hRound X Y input output u out ψ
        (by rw [he]; exact hχ X Y g) (by rw [he]; exact hzero X Y g) ε hε
    have huo := hL₁ X Y g
    rw [← reference_flow G φ pair hH X Y] at huo
    have hz := chordFlowStrip_energy_eq_zero_of_closedDarboux_image hσ u ψ _ _ (Q X Y g)
      (hvK.mono_right (hsrc X Y g)) (hL₀ X Y g) huo (hIso₀ X Y g) (hIso₁ X Y g)
      (hform X Y g) hends
    exact u.not_nonstationary_of_energy_eq_zero hz hu

end JainFirst.Floer.V4
