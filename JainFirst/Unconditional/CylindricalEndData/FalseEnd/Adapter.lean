module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Interfaces
public import JainFirst.Unconditional.CylindricalEndData.Boundary.FalseSeed
public import JainFirst.Unconditional.SelectedWeight.Main
public import JainFirst.Unconditional.OrdinaryStage.Selection
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Native.CompatibleCayleyTangentCoordinates

/-!
# The false-end adapter: short packages (agent `fer`)

Proved here (statements in `Interfaces.lean`):

* `falseSeed`, `falseRange`, `falseFreeRegion`: the seed of `(s, false)` is `mixedStageRoundData a`, the upper
  brane range of `(s, false)` is `edgeStage s`, the permitted region is the free target of the reference.
* **T** `falseChordTransport`, **FC** `falseCollars`, **FV** `falseVisits`: the transports between the end
  chords/visits/collars of the false indices and the stage chords/visits/collars of `StagePerturbation`.
* **AR** `activeEndsRound`: round chord ends of every datum of an `ActiveHeightFamily` (copy of
  `HeightStagePerturbation.ends_round`, `StagePerturbation/Family.lean:142`).
* **W'** `datumWeightCap`: one weight cap from the axes for every datum with the height Hamiltonian and round chord
  ends, at every stage (copy of `heightWeightCap_exists`, `SelectedWeight/Main.lean:62`, member replaced by datum).
* **I** `falseFamilies`: the literal family `p ↦ Q.data p (s, false)` is an `ActiveHeightFamily`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block.F3
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StagePerturbation
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Escape

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

/-! ## Generic transports along equal data, upper sets and free regions -/

/-- Chord starts along equal data and equal upper sets. -/
theorem chordStarts_transport {A A' : StripData σ} (hA : A = A') {L L' : Set Pt} (hL : L = L')
    {X : Set Pt} (h : ∀ g : HamiltonianChord A G.vertexConstraint L, g.val chordStart ∈ X) :
    ∀ g : HamiltonianChord A' G.vertexConstraint L', g.val chordStart ∈ X := by
  subst hA hL
  exact h

/-- Visits along equal upper sets and equal free regions. -/
theorem visits_transport {A : StripData σ} {L L' : Set Pt} (hL : L = L') {F F' : Set (ℝ × Pt)}
    (hF : F = F')
    (h : ∀ (input output : HamiltonianChord A G.vertexConstraint L) (u : Strip A input output),
      u.Nonstationary → ∃ W : Set (ℝ × ℝ), IsOpen W ∧ W.Nonempty ∧ ∀ z ∈ W, z ∈ Floer.openStrip ∧
        (z.2, stripMap u.map z) ∈ F ∧ stripTimeDerivative A u.map z ≠ 0 ∧
        (𝓝 (z.2, stripMap u.map z)).comap (fun w ↦ (w.2, stripMap u.map w)) ≤ 𝓝 z) :
    ∀ (input output : HamiltonianChord A G.vertexConstraint L') (u : Strip A input output),
      u.Nonstationary → ∃ W : Set (ℝ × ℝ), IsOpen W ∧ W.Nonempty ∧ ∀ z ∈ W, z ∈ Floer.openStrip ∧
        (z.2, stripMap u.map z) ∈ F' ∧ stripTimeDerivative A u.map z ≠ 0 ∧
        (𝓝 (z.2, stripMap u.map z)).comap (fun w ↦ (w.2, stripMap u.map w)) ≤ 𝓝 z := by
  subst hL hF
  exact h

/-- Realized-chart regularity along equal upper sets (same branes). -/
theorem actualRegular_transport {A : StripData σ} {L L' : Set Pt} (hL : L = L')
    {lower upper : BraneData Iₛ Pt} {δ : ℝ}
    (h : ∀ (i o : HamiltonianChord A G.vertexConstraint L) (u : Strip A i o), u.Nonstationary →
      ActualStripStateRegular lower upper δ u) :
    ∀ (i o : HamiltonianChord A G.vertexConstraint L') (u : Strip A i o), u.Nonstationary →
      ActualStripStateRegular lower upper δ u := by
  subst hL
  exact h

/-! ## The false indices at the manuscript structures -/

section False

variable (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)

/-- The seed of every false index is the round height datum (`falseSeedRound` at the actual `Φ`). -/
theorem falseSeed (a : D → Vec3) (s : Finset E) : P a (s, false) = mixedStageRoundData a :=
  falseSeedRound E (nativeTraceEdgeEndDiffeomorph hR (Fact.out (p := R < 1 / 8)) edge)
    (manuscriptUpper_compatible hR edge) a s

/-- The upper brane of a false index parametrizes the stage. -/
theorem falseRange (s : Finset E) :
    range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (s, false)) = edgeStage s :=
  range_nativeStageParam s

/-- The permitted region of a collar is the free target of the reference datum. -/
theorem falseFreeRegion (a : D → Vec3) (U : Set Pt) :
    endFreeRegion hJ₀ Up hUp a U = chordFlowFreeTarget (mixedStageRoundData a) U := by
  change chordFlowFreeTarget (P a (∅, false)) U = _
  rw [falseSeed edge hR a ∅]

/-- The end stage brane of a false index is the stage brane. -/
theorem falseBrane (s : Finset E) :
    nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (s, false) = nativeStageBrane s := by
  rfl

/-- **Package T.** -/
theorem falseChordTransport : FalseChordTransport G φ edge hR := by
  intro A s δ h
  rw [falseBrane edge hR s]
  exact actualRegular_transport G (falseRange edge hR s).symm h

/-- **Package FC.** -/
theorem falseCollars : FalseCollars G edge hR := by
  intro a U hU
  exact ⟨hU.1, fun stage g ↦
    chordStarts_transport G (falseSeed edge hR a stage) (falseRange edge hR stage) (hU.2 (stage, false)) g⟩

/-- **Package FV.** -/
theorem falseVisits : FalseVisits G edge hR := by
  intro a U A s h
  exact visits_transport G (falseRange edge hR s) (falseFreeRegion edge hR a U) h

/-- **Package I.** The literal family of the false index `(s, false)` is an `ActiveHeightFamily`. -/
theorem falseFamilies : FalseFamilies edge hR := by
  intro a U Q s
  have hFree := falseFreeRegion edge hR a U
  have hbase : ∀ q, Q.baseCoefficient (s, false) q = 0 :=
    falseBaseCoefficientZero E (nativeTraceEdgeEndDiffeomorph hR (Fact.out (p := R < 1 / 8)) edge)
      (manuscriptUpper_compatible hR edge) a U Q s
  have hround : ∀ q : ℝ × Pt, (P a (s, false)).complexStructure.tangentEndomorphism q =
      (potentialProductStructure (Dart E)).toEndomorphism q.2 :=
    originalHeightData_false_tangentEndomorphism
      (nativeTraceEdgeEndDiffeomorph hR (Fact.out (p := R < 1 / 8)) edge)
      (manuscriptUpper_compatible hR edge) a s
  refine ⟨{ support := Q.support (s, false)
            cutoff := Q.cutoff (s, false)
            radius := Q.radius (s, false)
            data := fun p ↦ Q.data p (s, false)
            active_support := fun q hq ↦ Q.cutoff_support (s, false) (subset_tsupport _ hq)
            smoothCutoff := Q.cutoff_smooth (s, false)
            radius_pos := Q.radius_pos (s, false)
            cutoff_support := fun q ↦ by rw [← hFree]; exact Q.cutoff_active (s, false) q
            sameHamiltonian := fun p ↦
              (Q.sameHamiltonian p (s, false)).trans (congrArg StripData.hamiltonian (falseSeed edge hR a s))
            jointSmooth := Q.jointSmooth (s, false)
            coefficient := fun q ↦ by
              have h := Q.coefficient q.1 (s, false) q.2
              simp only [hbase, zero_add] at h
              unfold compatibleCayleyFormula at h
              exact h
            zero_round := fun q ↦ (Q.frozen 0 (s, false) q (Or.inl rfl)).trans (hround q)
            frozen := fun p q hq ↦
              (Q.frozen p (s, false) q (Or.inr (by rw [hFree]; exact hq))).trans (hround q) },
    fun _ ↦ rfl⟩

end False

/-! ## Round chord ends and the weight cap of a datum -/

/-- **Package AR.** Copy of `HeightStagePerturbation.ends_round` (`StagePerturbation/Family.lean:142`). -/
theorem activeEndsRound : ActiveEndsRound G := by
  intro a U fam hU p stage g
  let g₀ : mixedStageChord G (mixedStageRoundData a) stage :=
    ⟨g.val, by
      obtain ⟨h₀, h₁, hs, hv⟩ := g.property
      refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
      simpa only [fam.sameHamiltonian p] using hv t ht⟩
  let f (q : ℝ × Pt) := chordFlow (mixedStageRoundData a) q.1 0 q.2
  have hf : Continuous f :=
    (chordFlow_contMDiff (mixedStageRoundData a) hω).continuous.comp
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  refine ⟨f ⁻¹' interior U, isOpen_interior.preimage hf, ?_, ?_⟩
  · intro t ht
    change chordFlow (mixedStageRoundData a) t 0 (g₀.val (chordParameter t)) ∈ interior U
    rw [← chord_eq_flow (mixedStageRoundData a) hω g₀ (chordParameter t),
      show (chordParameter t : ℝ) = t from congrArg Subtype.val (projIcc_of_mem zero_le_one ht),
      chordFlow_trans (mixedStageRoundData a) hω, chordFlow_self]
    exact hU.2 stage g₀
  · intro q hq
    exact fam.frozen p q fun h ↦ h.2 (interior_subset hq)

/-- **Package W'.** Copy of `heightWeightCap_exists` (`SelectedWeight/Main.lean:62`) for an arbitrary datum with the
height Hamiltonian and round chord ends, at every stage. -/
theorem datumWeightCap : DatumWeightCap G φ := by
  intro a ha
  have hnd := genericHeightAxes_nondegenerate G φ ha
  have hfin := genericHeightAxes_finite G φ ha
  obtain ⟨ε₁, hε₁, hFred⟩ :=
    exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts G φ a hnd hfin
  obtain ⟨ε₂, hε₂, hModels⟩ := exists_mixedStageCompatibleCore_uniform_endModels G φ a hnd hfin
  obtain ⟨m, hm, gap, hgap⟩ := exists_reference_spectralCap G φ ha
  obtain ⟨γ, hγ, hDecay⟩ := exists_mixedStageCompatibleCore_memberUniform_C1 G φ a hnd hfin
  refine ⟨min (min ε₁ ε₂) (min m γ), lt_min (lt_min hε₁ hε₂) (lt_min hm hγ), ?_⟩
  intro δ hδ hδε A hH hRound s i o
  have h₁ : δ < ε₁ := hδε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ : δ < ε₂ := hδε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ : δ < m := hδε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : δ < γ := hδε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hchord (g : mixedStageChord G A s) : HeightChordAdmissible G φ A s g δ := by
    let g₀ : mixedStageChord G (mixedStageRoundData a) s := ⟨g.val, by
      obtain ⟨k₀, k₁, ks, kv⟩ := g.property
      refine ⟨k₀, k₁, ks, fun t ht ↦ ?_⟩
      simpa only [hH] using kv t ht⟩
    obtain ⟨ψ, hx, c, hzero, hl, hu, hJ, hInv⟩ := hModels A hH s g
    exact ⟨⟨gap s g₀, ⟨hδ, h₃.trans (hgap s g₀).1⟩,
        endSpectralRealization_of_roundEnds G φ a hH (hRound s) g g₀ rfl (hgap s g₀).2⟩,
      ⟨ψ, hx, c, hzero, hl, hu, hJ, fun δ' hδ' ↦ hInv δ' (hδ'.trans_lt h₂)⟩,
      γ, h₄, fun out ↦ hDecay A hH hRound s g out⟩
  exact ⟨⟨hchord i, hchord o⟩, fun u ↦ hFred A hH hRound s i o u δ hδ h₁⟩

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
