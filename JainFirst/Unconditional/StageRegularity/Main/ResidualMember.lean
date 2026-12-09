module

public import JainFirst.Unconditional.StageRegularity.Main.AllStrips

/-!
# The action `mixed-regularity` in residual form, with the explicit member

For generic axes the collar `U` and the perturbation family `fam` of
`mixed-regularity--admissible-perturbation-region` are chosen from the axes alone; for every local
packet, every weight `δ` of all members and every member `P₀`, the parameters `p` for which every
strip of every stage `s ≠ ∅` of the member `perturbedMember P₀ fam hU p` has onto retained
linearization form a residual set of the Hilbert parameter space. The statement and the proof are
those compiled by the statement referee of the action (`mrref_residual_member`); the proof repeats
the argument of the checked assembly from the package theorems.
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

/-- **Residual form of the action.** The collar and the family depend on the axes alone; for every
packet, every weight of all members and every member `P₀`, residually many parameters `p` give a
member `perturbedMember P₀ fam hU p` all of whose retained sections at the stages `s ≠ ∅` have onto
linearization (stationary and nonstationary strips, any index). -/
theorem residualRegularMember {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} (ha : GenericHeightAxes G φ a) :
    ∃ (U : Set (Dart E → UnitSphere)) (hU : FrozenCollars G a U)
      (fam : HeightStagePerturbation a U),
      ∀ {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters)
        (δ : ℝ), (∀ P : OrdinaryStageFamily G φ a F aL, StageWeight G φ P δ) →
        ∀ P₀ : OrdinaryStageFamily G φ a F aL,
          ∀ᶠ p in residual HilbertParameters,
            ∀ hw : StageWeight G φ (perturbedMember P₀ fam hU p) δ,
              AllStripsRegular G φ (perturbedMember P₀ fam hU p) hw := by
  obtain ⟨U, hU, hVisits, fam, -⟩ := admissiblePerturbationRegion G φ a ha
  refine ⟨U, hU, fam, fun {εL} F aL δ hW P₀ ↦ ?_⟩
  have hδ : 0 < δ := (hW P₀).1
  have hData : ∀ (p : HilbertParameters) (s : Finset E), HeightStage G s →
      (perturbedMember P₀ fam hU p).data s = fam.data p :=
    fun p s hs ↦ perturbedMember_height P₀ fam hU p hs
  have hFred : ∀ (p : HilbertParameters) (s : Finset E), HeightStage G s →
      ∀ (i o : mixedStageChord G (fam.data p) s) (v : Strip (fam.data p) i o),
        MixedStageCompatibleCoreFredholmAt G φ a v δ := by
    intro p s hs
    have h : ∀ (i o : mixedStageChord G ((perturbedMember P₀ fam hU p).data s) s)
        (v : Strip ((perturbedMember P₀ fam hU p).data s) i o),
        MixedStageCompatibleCoreFredholmAt G φ a v δ :=
      fun _ _ v ↦ stageWeight_fredholmAt G φ (perturbedMember P₀ fam hU p) (hW _) hs v
    rw [hData p s hs] at h
    exact h
  have hVis : ∀ (p : HilbertParameters) (s : Finset E), HeightStage G s →
      RequiredVisits G a U (fam.data p) s := by
    intro p s hs
    have h := hVisits F aL (perturbedMember P₀ fam hU p) s hs
    rw [hData p s hs] at h
    exact h
  have hJets : ∀ (p : HilbertParameters) (s : Finset E), HeightStage G s →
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
  have hCentres : ∀ (p : HilbertParameters) (s : Finset E), HeightStage G s →
      ∀ (i o : mixedStageChord G (fam.data p) s) (v : Strip (fam.data p) i o), v.Nonstationary →
        Nonempty (MixedJointCenter G φ a fam p v δ) :=
    fun p s hs i o v hv ↦ jointCentersExist G φ a ha fam hU δ hδ hFred p s hs (hVis p s hs) i o v hv
  filter_upwards [residualRegular G φ a ha fam hU δ hδ hJets hCentres] with p hp
  intro hw s hs i o u
  refine surjective_selectedSection_of_retainedRegular G φ _ hw ?_ s hs i o u
  intro s' hs' i' o' u' hu'
  by_cases hh : HeightStage G s'
  · obtain ⟨r⟩ := hp s' hh _ (hData p s' hh) i' o' u' hu'
    exact surjective_of_mixedStripRegular G φ (frameConjugacy G φ) fam p hδ r _
  · exfalso
    have hd : FinalDisjoint G := by
      by_contra hd
      exact hh ⟨hs', fun h ↦ hd h.2⟩
    have hsU : s' = Finset.univ := by
      by_contra hsU
      exact hh ⟨hs', fun h ↦ hsU h.1⟩
    subst hsU
    exact (hw.2.2 hd).false i'

end JainFirst.Unconditional.StageRegularity
