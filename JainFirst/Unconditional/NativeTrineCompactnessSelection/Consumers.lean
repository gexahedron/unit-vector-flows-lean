module

public import JainFirst.Unconditional.NativeTrineCompactnessSelection.Selection
import all JainFirst.Floer.BrokenStrips
import all JainFirst.Floer.StripTopologyCore

/-!
# Compactness theorems on the one retained local datum and weight

These are direct consumers of `RetainedSelection`. They use its literal
`family.data parameter`, positive `weight` and original off-centre
regularity. The cap theorems are never reselected using the datum.

The selected-chain consumer states precisely the preservation exposed by
the published selected-chain theorem: level count, subsequence and cost.
It does not assert additional equalities for returned centres or profiles,
and does not close the separate native index-two breaking action.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineCompactnessSelection

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise TrineAmbient
open NativeBaseStageRelativeEnergyMaslov

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {heightCap externalCap : ℝ}
  (K : RetainedSelection G φ axes ε hε hπ heightCap externalCap)

/-- The selected-chain theorem applies at this exact original packet weight.
No new regularity, small-weight, source-index additivity or strict-subdisc
energy hypothesis is introduced. -/
theorem RetainedSelection.selected_chain
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output) {A χ : ℝ} {N : ℕ}
    (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ)
    (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ)
    (hχ : 0 < χ) (hBound : ∀ n, (u n).energy ≤ A)
    (hu : ∀ n, (u n).Nonstationary)
    (hm : ∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T K.weight 2)
    (hσ : StrictMono σ) (hBudget : ((N + 1 : ℕ) : ℝ) * χ ≤ A)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hOrdered : ∀ᶠ n in atTop, StrictMono (fun i ↦ c i n))
    (hSmall : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η)
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∃ P : TrineHeightIndexedProfileChain u K.weight A 2,
      P.extraLevels = N ∧ P.subsequence = σ ∧ P.cost = χ ∧ P.extraLevels ≤ 1 ∧
      (P.extraLevels = 1 → ∀ i,
        IsOpen ({(stripPoint (K.family.data K.parameter) (P.profile i).input
          (P.profile i).output ⟨(P.profile i).strip, P.nonstationary i⟩)} :
            Set (Floer.StripModuli (P.profile i).input (P.profile i).output))) := by
  have hWeight : K.weight < selectedChainCap ε hε hπ :=
    K.weight_compactness.trans_le (compactnessCap_le_selectedChainCap ε hε hπ)
  exact (Classical.choose_spec
    (exists_trineHeight_family_uniform_selected_indexTwo_chain ε hε hπ)).2
      (K.family.data K.parameter) (K.family.height K.parameter) (K.family.roundEnds K.parameter)
      K.weight K.weight_pos hWeight K.offCenter u σ c p hχ hBound hu hm hσ
      hBudget hOrder hOrdered hSmall hZ

/-- The complete index-two concentration alternative applies to this same
datum and retained weight. Original fixed-end energy constancy and source
nonstationarity are conclusions; no energy cutoff is assumed. -/
theorem RetainedSelection.concentration_alternative
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output)
    (hSourceIndex : ∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T K.weight 2) :
    (∀ n, (u n).energy = (u 0).energy) ∧ (∀ n, (u n).Nonstationary) ∧
    ((∃ (σ : ℕ → ℕ) (b : BrokenStrip input output),
      StrictMono σ ∧ StripConvergesWithoutBubbles (u ∘ σ) b ∧
      1 ≤ b.length ∧ b.length ≤ 2 ∧ b.energy = (u 0).energy ∧
      (b.length = 2 → ∀ i,
        IsOpen ({(stripPoint (K.family.data K.parameter) (b.chord i.succ) (b.chord i.castSucc)
          ⟨b.level i, b.nonstationary i⟩)} :
            Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc))))) ∨
      Nonempty (TrineHeightCriticalBoundaryProfile u)) := by
  have hWeight : K.weight < concentrationCap ε hε hπ :=
    K.weight_compactness.trans_le (compactnessCap_le_concentrationCap ε hε hπ)
  exact (Classical.choose_spec
    (exists_trineHeight_family_uniform_indexTwo_concentration_alternative ε hε hπ)).2
      (K.family.data K.parameter) (K.family.height K.parameter) (K.family.roundEnds K.parameter)
      K.weight K.weight_pos hWeight K.offCenter u hSourceIndex

/-- The explicitly retained relative-chain cap supplies the actual law on
the same datum and weight. Stationary chain components remain permitted. -/
theorem RetainedSelection.relative_chain :
    LocalRelativeChainEnergyIndexAt (K.family.data K.parameter) K.weight := by
  have hWeight : K.weight < relativeChainCap ε hε hπ :=
    K.weight_compactness.trans_le (compactnessCap_le_relativeChainCap ε hε hπ)
  exact (Classical.choose_spec
    (exists_trineHeight_family_uniform_relativeChain_energy_index ε hε hπ)).2
      (K.family.data K.parameter) (K.family.height K.parameter) (K.family.roundEnds K.parameter)
      K.weight K.weight_pos hWeight

end JainFirst.Unconditional.NativeTrineCompactnessSelection
