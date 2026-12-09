module

public import JainFirst.Pairwise.MixedStageRoundData
public import JainFirst.Floer.V4.PairExistence.RoundReference
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Native.BlockF2CompatibleStripInverse
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Application

import all JainFirst.Floer.V4.PairExistence.RoundReference
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Round constant end operators for proper stages

The two model planes are actual tangent images of the lower trine product
and the inverse-flow image of the upper stage. The forward chord flow
preserves the round structure, so its straightening has the fixed initial
complex structure. Transversality gives a bounded weighted inverse.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Mₛ" => (D → UnitSphere)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Eₛ" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => graphBranes G φ Floer.V2.Label.vertex
local notation "J₀" => potentialProductStructure D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


namespace MixedStageChordCorner

/-- Constant planes in the exact differential-of-flow frame at the chord. -/
def planes {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {P : StripData (I := Iₛ) σ} {s : Finset E} {g : mixedStageChord G P s}
    (c : MixedStageChordCorner G φ P s g) (side : Bool) (_ : ℝ) : Submodule ℝ Eₛ :=
  if side then
    (mfderiv (nativeStageModel s) Iₛ
      (chordFlow (I := Iₛ) P 1 0 ∘ nativeStageParam s) c.upper).range
  else (mfderiv Iᵥ Iₛ (vertexBraneParam G φ) c.lower).range

omit [Fintype V] in
private theorem chordMatch {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {P : StripData (I := Iₛ) σ} {s : Finset E} {g : mixedStageChord G P s}
    (c : MixedStageChordCorner G φ P s g) :
    chordFlow (I := Iₛ) P 0 1 (vertexBraneParam G φ c.lower) = nativeStageParam s c.upper := by
  rw [c.atLower, c.atUpper]
  exact chord_eq_flow P (hσ).isNondegenerate g chordFinish

/-- The two displayed native planes are complementary and both Lagrangian
for the symplectic form at the actual initial point. -/
theorem complementaryLagrangians {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {P : StripData (I := Iₛ) σ} {s : Finset E} {g : mixedStageChord G P s}
    (c : MixedStageChordCorner G φ P s g)
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel s) P (hσ).isNondegenerate
      (vertexBraneParam G φ) (nativeStageParam s) (chordFlow (I := Iₛ) P 0)) :
    let Ω : SymplecticForm Eₛ := (hσ).isNondegenerate.symplecticFormAt (g.val chordStart)
    IsCompl (c.planes false 0) (c.planes true 0) ∧
      Ω.IsLagrangian (c.planes false 0) ∧ Ω.IsLagrangian (c.planes true 0) := by
  have hcomp := chordFlowReverse_tangent_isCompl (I₀ := Iᵥ) (I₁ := nativeStageModel s)
    P hσ hnd c.lower c.upper c.chordMatch
  have hrev := chordFlowReverse_lagrangianEmbedding (I₁ := nativeStageModel s) P hσ hnd.2.1 1
  have h₀ := (hσ).isNondegenerate.isLagrangianMap_iff_forall.1 hnd.1.isLagrangianMap c.lower
  have h₁ := (hσ).isNondegenerate.isLagrangianMap_iff_forall.1 hrev.isLagrangianMap c.upper
  let Ω (x : Mₛ) : SymplecticForm Eₛ := (hσ).isNondegenerate.symplecticFormAt x
  have hu : (chordFlow (I := Iₛ) P 1 0 ∘ nativeStageParam s) c.upper = g.val chordStart := by
    change chordFlow (I := Iₛ) P 1 0 (nativeStageParam s c.upper) = g.val chordStart
    rw [← c.chordMatch, chordFlow_trans P (hσ).isNondegenerate, chordFlow_self, c.atLower]
  change (Ω (vertexBraneParam G φ c.lower)).IsLagrangian (c.planes false 0) at h₀
  change (Ω ((chordFlow (I := Iₛ) P 1 0 ∘ nativeStageParam s) c.upper)).IsLagrangian
    (c.planes true 0) at h₁
  rw [c.atLower] at h₀
  rw [hu] at h₁
  exact ⟨hcomp, h₀, h₁⟩

end MixedStageChordCorner

/-- The native round end coefficient at the original initial chord point. -/
def mixedStageRoundStructure {P : StripData (I := Iₛ) σ} {s : Finset E} (g : mixedStageChord G P s) :
    AlmostComplexStructure Eₛ :=
  (J₀).almostComplexStructureAt (g.val chordStart)

/-- The literal weighted constant model has an inverse on an open interval
of weights, by the complementary actual planes rather than a gap premise. -/
theorem exists_mixedStage_smallWeight_roundPrincipal_isInvertible
    {a : D → Vec3} {s : Finset E} {g : mixedStageChord G (mixedStageRoundData a) s}
    (c : MixedStageChordCorner G φ (mixedStageRoundData a) s g)
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel s)
      (mixedStageRoundData a) (hσ).isNondegenerate (vertexBraneParam G φ)
      (nativeStageParam s) (chordFlow (mixedStageRoundData a) 0)) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| < ε →
      (stripConstantPrincipal (mixedStageRoundStructure G g).toLinearMap.toContinuousLinearMap
        δ c.planes 4).IsInvertible := by
  obtain ⟨htrans, h₀, h₁⟩ := c.complementaryLagrangians hnd
  have hJ := ((productStructure_compatible D).compatibleAt (g.val chordStart))
  have he : c.planes = (fun (side : Bool) (_ : ℝ) ↦
      if side = true then c.planes true 0 else c.planes false 0) := by
    funext side t
    cases side <;> simp [MixedStageChordCorner.planes]
  rw [he]
  exact exists_smallWeight_stripConstantPrincipal_isInvertible hJ h₀ h₁ htrans.disjoint

/-- For the same selected height datum, one open interval controls the
native end gaps and the actual invertible round models of *all* stage
chords. In particular any one weight in this interval serves both ends
of every proper-stage strip. -/
theorem exists_mixedStage_uniform_roundEndModels :
    ∃ a : D → Vec3, let P := mixedStageRoundData a
      (∀ s : Finset E, NondegeneratePair
        (I₀ := (B).model) (I₁ := (nativeStageBrane s).model)
        P (hσ).isNondegenerate (B).embedding (nativeStageBrane s).embedding (chordFlow P 0)) ∧
      (∀ s : Finset E, Finite (mixedStageChord G P s)) ∧
      ∃ ε > 0, ∃ gap : ∀ s : Finset E, mixedStageChord G P s → ℝ,
        ∀ s g, ε < gap s g ∧
          EndSpectralRealization P B (nativeStageBrane s) (chordFlow P 0) g (gap s g) ∧
          ∃ c : MixedStageChordCorner G φ P s g, ∀ δ : ℝ, |δ| < ε →
            (stripConstantPrincipal (mixedStageRoundStructure G g).toLinearMap.toContinuousLinearMap
              δ c.planes 4).IsInvertible := by
  classical
  obtain ⟨a, hnd, hfinite, δ₀, hδ₀, gap, hSpec⟩ :=
    exists_mixedStage_uniform_spectralWeight G φ (roundReferenceStripData D)
  let P := mixedStageRoundData a
  let c (s : Finset E) (g : mixedStageChord G P s) :
      MixedStageChordCorner G φ P s g := Classical.choice (nonempty_mixedStageChordCorner G φ g)
  choose radius hpos hInv using (fun (s : Finset E) (g : mixedStageChord G P s) ↦
    exists_mixedStage_smallWeight_roundPrincipal_isInvertible G φ (c s g) (hnd s))
  let Chords := Σ s : Finset E, mixedStageChord G P s
  let : ∀ s : Finset E, Finite (mixedStageChord G P s) := hfinite
  let : ∀ s : Finset E, Fintype (mixedStageChord G P s) := fun _ ↦ Fintype.ofFinite _
  let : Fintype Chords := inferInstance
  let r (g : Chords) : ℝ := radius g.1 g.2
  refine ⟨a, hnd, hfinite, ?_⟩
  by_cases hn : (Finset.univ : Finset Chords).Nonempty
  · let m := Finset.univ.inf' hn r
    have hm : 0 < m := (Finset.lt_inf'_iff hn).2 fun q _ ↦ hpos q.1 q.2
    let ε := min δ₀ m
    refine ⟨ε, lt_min hδ₀ hm, gap, fun s g ↦ ?_⟩
    refine ⟨(min_le_left _ _).trans_lt (hSpec s g).1.2, (hSpec s g).2, c s g, fun δ hδ ↦ ?_⟩
    exact hInv s g δ (hδ.trans_le ((min_le_right _ _).trans
      (Finset.inf'_le r (Finset.mem_univ (⟨s, g⟩ : Chords)))))
  · refine ⟨1, by norm_num, gap, fun s g ↦ ?_⟩
    exact (hn ⟨⟨s, g⟩, Finset.mem_univ _⟩).elim

end JainFirst.Pairwise
