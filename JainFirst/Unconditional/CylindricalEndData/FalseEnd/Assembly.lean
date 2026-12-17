module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Interfaces
public import JainFirst.Unconditional.CylindricalEndData.Boundary.FalseSeed
public import JainFirst.Unconditional.CylindricalEndData.Escape.Main

/-!
# Assembly of `cylindrical-test-curves--false-end-residual-regularity` from the package statements

Machine-checked plan (`research/agents/cyl_end_data/false_end/survey/PLAN.md`): the package statements of
`Interfaces.lean`, taken as **explicit hypotheses**, imply the action; the only other inputs are proved theorems
(`falseEndGenericAxes`, `retainedEscapeCollar`). Nothing about the packages is proved here.

* `falseEndResidualRegularity_of_packages`: I, FC, FV, AR, E', C', R', X, T ⟹ `FalseEndResidualRegularity`.
  The family is the literal `p ↦ Q.data p (s, false)` (package I), selected anew; no member of `mixed-regularity` and
  no `residualRegularMember` is used.
* `falseEndWeightCap_of_packages`: W', I, FC, AR ⟹ `FalseEndWeightCap`.
* `falseEndRegular_allStages`: one residual set for all stages (finitely many).
* `retainedFalseEndRegularity_of`: the action and the cap at the retained collar of `retainedEscapeCollar`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StagePerturbation JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.SelectedEndJets
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Escape

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Λ" => HilbertParameters
local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

/-- **The plan, machine-checked.** The package statements imply the action. -/
theorem falseEndResidualRegularity_of_packages (hI : FalseFamilies edge hR)
    (hFC : FalseCollars G edge hR) (hFV : FalseVisits G edge hR) (hAR : ActiveEndsRound G)
    (hE : DatumEndJets G φ) (hC : ActiveJointCentersExist G φ) (hRes : ActiveResidualRegular G φ)
    (hX : ActiveRegularRealized G φ) (hT : FalseChordTransport G φ edge hR) :
    FalseEndResidualRegularity G φ edge hR := by
  intro a hEnd U hU Q hVis δ hW s
  have ha : GenericHeightAxes G φ a :=
    falseEndGenericAxes V E G φ edge hR (Fact.out (p := R < 1 / 8)) hJ₀ Up hUp a hEnd
  have hFrozen : FrozenCollars G a U := hFC a U hU
  obtain ⟨fam, hfam⟩ := hI a U Q s
  have hδ : 0 < δ := hW.1
  have hH : ∀ p : Λ, (Q.data p (s, false)).hamiltonian = (mixedStageRoundData a).hamiltonian :=
    fun p ↦ by rw [← hfam p]; exact fam.sameHamiltonian p
  have hRound : ∀ (p : Λ) (stage : Finset E), MixedStageCompatibleCoreRoundEnds G (Q.data p (s, false)) stage :=
    fun p ↦ by rw [← hfam p]; exact hAR a fam hFrozen p
  have hFred : ∀ (p : Λ) (i o : mixedStageChord G (fam.data p) s) (v : Strip (fam.data p) i o),
      MixedStageCompatibleCoreFredholmAt G φ a v δ := by
    intro p
    rw [hfam p]
    exact fun i o v ↦ (hW.2 p s i o).2 v
  have hReq : ∀ p : Λ, RequiredVisits G a U (fam.data p) s := by
    intro p
    rw [hfam p]
    exact hFV a U _ s (hVis p s)
  have hJets : ∀ (p : Λ) (i o : mixedStageChord G (fam.data p) s),
      ∃ rate : ℝ, δ < rate ∧ AmbientEndJets G (fam.data p) s i o rate := by
    intro p
    rw [hfam p]
    exact fun i o ↦ hE a ha _ (hH p) (hRound p) s i o δ hδ (hW.2 p s i o).1
  have hCentres : ∀ (p : Λ) (i o : mixedStageChord G (fam.data p) s) (v : Strip (fam.data p) i o),
      v.Nonstationary → Nonempty (ActiveJointCenter G φ a fam p v δ) :=
    fun p i o v hv ↦ hC a ha fam hFrozen δ hδ s hFred p (hReq p) i o v hv
  filter_upwards [hRes a ha fam δ hδ s hJets hCentres] with p hp
  exact hT (Q.data p (s, false)) s δ fun i o u hu ↦
    let ⟨r⟩ := hp (Q.data p (s, false)) (hfam p).symm i o u hu
    hX a fam p u δ r

/-- The false part of the weight cap from the packages. -/
theorem falseEndWeightCap_of_packages (hW : DatumWeightCap G φ) (hI : FalseFamilies edge hR)
    (hFC : FalseCollars G edge hR) (hAR : ActiveEndsRound G) : FalseEndWeightCap G φ edge hR := by
  intro a hEnd
  have ha : GenericHeightAxes G φ a :=
    falseEndGenericAxes V E G φ edge hR (Fact.out (p := R < 1 / 8)) hJ₀ Up hUp a hEnd
  obtain ⟨ε, hε, hcap⟩ := hW a ha
  refine ⟨ε, hε, fun U hU Q δ hδ hδε ↦ ⟨hδ, fun p s ↦ ?_⟩⟩
  obtain ⟨fam, hfam⟩ := hI a U Q s
  rw [← hfam p]
  exact hcap δ hδ hδε (fam.data p) (fam.sameHamiltonian p) (hAR a fam (hFC a U hU) p) s

/-- One residual set for all stages at once (finitely many stages). -/
theorem falseEndRegular_allStages (h : FalseEndResidualRegularity G φ edge hR) (a : D → Vec3)
    (hEnd : ∀ s : Finset E,
      NondegenerateChordEndpoints (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
        (I₁ := nativeStageModel s)
        (originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a (s, false))
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (s, false)))
    (U : Set Pt) (hU : EndCollar G edge hJ₀ Up hUp hR a U) (Q : EndFamily hJ₀ Up hUp a U)
    (hVis : ∀ (p : Λ) (s : Finset E), EndVisits G edge hJ₀ Up hUp hR a U (Q.data p (s, false)) (s, false))
    (δ : ℝ) (hW : FalseEndWeight G φ edge hR a U Q δ) :
    ∀ᶠ p in residual Λ, ∀ s : Finset E, FalseEndRegular G φ edge hR a U Q p s δ :=
  Filter.eventually_all.2 fun s ↦ h a hEnd U hU Q hVis δ hW s

/-- **Retained form.** The action and the cap at the retained height, collar and end family of
`retainedEscapeCollar` (manuscript structures). -/
theorem retainedFalseEndRegularity_of (h : FalseEndResidualRegularity G φ edge hR)
    (hCap : FalseEndWeightCap G φ edge hR) : RetainedFalseEndRegularity G φ edge hR := by
  obtain ⟨a, hEnd, hFinite, N, hN, -, U, hUN, hU, hCE, Q, hQ, hEV⟩ :=
    retainedEscapeCollar G φ edge hJ₀ Up hUp hR
  obtain ⟨ε, hε, hcapQ⟩ := hCap a fun s ↦ hEnd (s, false)
  exact ⟨a, hEnd, hFinite, N, hN, U, hUN, hU, hCE, Q, hQ,
    ⟨ε, hε, fun δ hδ hδε ↦ hcapQ U hU Q δ hδ hδε⟩,
    fun δ hδ s ↦ h a (fun s ↦ hEnd (s, false)) U hU Q (fun p s ↦ (hEV p (s, false)).2) δ hδ s⟩

/-- The plan in retained form: the packages give `RetainedFalseEndRegularity`. -/
theorem retainedFalseEndRegularity_of_packages (hI : FalseFamilies edge hR)
    (hFC : FalseCollars G edge hR) (hFV : FalseVisits G edge hR) (hAR : ActiveEndsRound G)
    (hE : DatumEndJets G φ) (hC : ActiveJointCentersExist G φ) (hRes : ActiveResidualRegular G φ)
    (hX : ActiveRegularRealized G φ) (hT : FalseChordTransport G φ edge hR) (hW : DatumWeightCap G φ) :
    RetainedFalseEndRegularity G φ edge hR :=
  retainedFalseEndRegularity_of G φ edge hR
    (falseEndResidualRegularity_of_packages G φ edge hR hI hFC hFV hAR hE hC hRes hX hT)
    (falseEndWeightCap_of_packages G φ edge hR hW hI hFC hAR)

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
