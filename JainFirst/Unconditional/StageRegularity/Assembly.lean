module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.StagePerturbation.Main
public import JainFirst.Unconditional.SelectedEndJets.Main
public import JainFirst.Unconditional.SelectedWeight.Main

/-!
# Assembly of the action `mixed-regularity` from the package statements

This module proves, with the package statements of `Interfaces.lean` as **explicit hypotheses**,
that they imply the action. It is the machine-checked form of the plan
(`research/agents/mixed_regularity/survey/PLAN.md`); it proves nothing about the packages.

* `surjective_of_mixedStripRegular`: a regular witness (`MixedStripRegular`) of a strip and the
  frame conjugacy (`FrameConjugacy`) give an onto linearization for **every** completed physical
  section of the strip, in particular for the retained `selectedSection`.
* `mixedRegularity_of_packages`: `JointCentersExist`, `ResidualRegular` and `FrameConjugacy` imply
  `MixedRegularity`. The other inputs are proved theorems: `admissiblePerturbationRegion` (collar,
  family, visits for every member, the members `perturbedMember`), `stageWeight_fredholmAt`
  (Fredholm sections at the weight, node `mixed-index--fredholm-derivative` through
  `selected-weight`), `selectedEndJetsAction` (end jets above the weight), `selectedSection`.
* `mixedRegularityOrder_of`: the order of choices with the local selector (`selectedWeightOrder`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StagePerturbation
open JainFirst.Unconditional.SelectedEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "σ" => sphereProductForm D
local notation "Λ" => HilbertParameters
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A regular witness of a strip and the frame conjugacy make the linearization of every completed
physical section of that strip onto. -/
theorem surjective_of_mixedStripRegular (hT : FrameConjugacy G φ) {a : D → Vec3} {U : Set Pt}
    (fam : HeightStagePerturbation a U) (p : Λ) {A : StripData σ} {s : Finset E}
    {i o : mixedStageChord G A s} {u : Strip A i o} {δ : ℝ} (hδ : 0 < δ)
    (r : MixedStripRegular G φ a fam p u δ) (C : CompletedPhysicalSection G φ a u δ) :
    Surjective C.linearization := by
  obtain ⟨hA, p₁, i₁, o₁, hi₁, ho₁, v, J, b, hbCore, hbRegion, hMap, hZero, hOnto⟩ := r
  subst hA
  obtain ⟨e, t, he⟩ := hT a (fam.data p) (fam.sameHamiltonian p) (core v) u hδ J.transport
    J.background J.background_jet J.tube J.tube_literal J.features J.features_open J.domain
    (J.gSmooth p) (J.fSmooth p) J.background_mem b hbCore hMap C
  intro y
  obtain ⟨x, hx⟩ := hOnto (t.symm y)
  refine ⟨e x, ?_⟩
  have h := DFunLike.congr_fun he x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
  rw [h, hx, ContinuousLinearEquiv.apply_symm_apply]

/-- **The plan, machine-checked.** The package statements `JointCentersExist`, `ResidualRegular`
and `FrameConjugacy`, together with proved theorems only, imply the action `MixedRegularity`. -/
theorem mixedRegularity_of_packages (hC : JointCentersExist G φ) (hR : ResidualRegular G φ)
    (hT : FrameConjugacy G φ) : MixedRegularity G φ := by
  intro a ha εL F aL δ hW P₀
  obtain ⟨U, hU, hVisits, fam, -⟩ := admissiblePerturbationRegion G φ a ha
  have hδ : 0 < δ := (hW P₀).1
  have hData : ∀ (p : Λ) (s : Finset E), HeightStage G s →
      (perturbedMember P₀ fam hU p).data s = fam.data p :=
    fun p s hs ↦ perturbedMember_height P₀ fam hU p hs
  have hFred : ∀ (p : Λ) (s : Finset E), HeightStage G s →
      ∀ (i o : mixedStageChord G (fam.data p) s) (v : Strip (fam.data p) i o),
        MixedStageCompatibleCoreFredholmAt G φ a v δ := by
    intro p s hs
    have h : ∀ (i o : mixedStageChord G ((perturbedMember P₀ fam hU p).data s) s)
        (v : Strip ((perturbedMember P₀ fam hU p).data s) i o),
        MixedStageCompatibleCoreFredholmAt G φ a v δ :=
      fun _ _ v ↦ stageWeight_fredholmAt G φ (perturbedMember P₀ fam hU p) (hW _) hs v
    rw [hData p s hs] at h
    exact h
  have hVis : ∀ (p : Λ) (s : Finset E), HeightStage G s →
      RequiredVisits G a U (fam.data p) s := by
    intro p s hs
    have h := hVisits F aL (perturbedMember P₀ fam hU p) s hs
    rw [hData p s hs] at h
    exact h
  have hJets : ∀ (p : Λ) (s : Finset E), HeightStage G s →
      ∀ i o : mixedStageChord G (fam.data p) s,
        ∃ rate : ℝ, δ < rate ∧ AmbientEndJets G (fam.data p) s i o rate := by
    intro p s hs
    have h : ∀ i o : mixedStageChord G ((perturbedMember P₀ fam hU p).data s) s,
        ∃ rate : ℝ, δ < rate ∧
          AmbientEndJets G ((perturbedMember P₀ fam hU p).data s) s i o rate := by
      intro i o
      obtain ⟨rate, -, hr, -, hAmb, -⟩ :=
        selectedEndJetsAction G φ a F aL (perturbedMember P₀ fam hU p) δ (hW _) s hs.1 i o
      exact ⟨rate, hr, hAmb⟩
    rw [hData p s hs] at h
    exact h
  have hCentres : ∀ (p : Λ) (s : Finset E), HeightStage G s →
      ∀ (i o : mixedStageChord G (fam.data p) s) (v : Strip (fam.data p) i o), v.Nonstationary →
        Nonempty (MixedJointCenter G φ a fam p v δ) :=
    fun p s hs i o v hv ↦ hC a ha fam hU δ hδ hFred p s hs (hVis p s hs) i o v hv
  obtain ⟨p, hp⟩ := (dense_of_mem_residual (hR a ha fam hU δ hδ hJets hCentres)).nonempty
  have hReg : RegularAt G φ fam p δ := hp
  refine ⟨perturbedMember P₀ fam hU p, fun s hs ↦ perturbedMember_not_height P₀ fam hU p hs, ?_⟩
  intro hw s hs i o u hu
  by_cases hh : HeightStage G s
  · obtain ⟨r⟩ := hReg s hh _ (hData p s hh) i o u hu
    exact surjective_of_mixedStripRegular G φ hT fam p hδ r _
  · exfalso
    have hd : FinalDisjoint G := by
      by_contra hd
      exact hh ⟨hs, fun h ↦ hd h.2⟩
    have hsU : s = Finset.univ := by
      by_contra hsU
      exact hh ⟨hs, fun h ↦ hsU h.1⟩
    subst hsU
    exact (hw.2.2 hd).false i

/-- The action in the order of choices of `SelectedWeightOrder` (axes → cap → local selection at
the cap → weight of every member → regular member), from `MixedRegularity`. -/
theorem mixedRegularityOrder_of (h : MixedRegularity G φ) : MixedRegularityOrder G φ := by
  intro a ha
  obtain ⟨ε, hcap, hsel⟩ := selectedWeightOrder G φ a ha
  refine ⟨ε, hcap, fun {εL} R hR ↦ ?_⟩
  obtain ⟨rate, hrate, δ, hδ, hδε, F, aL, hRF, hW⟩ := hsel R hR
  exact ⟨rate, hrate, δ, hδ, hδε, F, aL, hRF, hW, fun P₀ ↦ h a ha F aL δ hW P₀⟩

/-- The plan in the order of choices: the three package statements imply `MixedRegularityOrder`. -/
theorem mixedRegularityOrder_of_packages (hC : JointCentersExist G φ) (hR : ResidualRegular G φ)
    (hT : FrameConjugacy G φ) : MixedRegularityOrder G φ :=
  mixedRegularityOrder_of G φ (mixedRegularity_of_packages G φ hC hR hT)

end JainFirst.Unconditional.StageRegularity
