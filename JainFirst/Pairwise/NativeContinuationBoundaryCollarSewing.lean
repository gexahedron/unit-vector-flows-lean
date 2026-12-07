module

public import JainFirst.Pairwise.NativeContinuationBoundaryCollar
import Mathlib.Topology.Piecewise

/-!
# Adjoining the same boundary collar to the original native square

The side band and the full original continuation square are joined along
their literal common lower boundary. The result is a continuous square
with the fixed lower Lagrangian and the unchanged upper track. On its
upper half it retains the entire original map, including both complete
end chords. Each physical piece is smooth; no smoothness across the
joining seam is asserted here.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeContinuationBoundaryCollar

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "IA" =>
  ((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I
local notation "A" => CobordismFixedBoundaryAmbient N

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod I)
    (CobordismFixedBoundaryAmbient N)} {D : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient N)}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient N)}

/-- Read the original square above the adjoining seam. -/
def originalReadout (u : ContinuationStrip D lower upper input output)
    (q : ChordInterval × ℝ) : A :=
  u.map (q.1, chordParameter (q.2 - 1))

/-- The actual collar on the lower half and the original square on the
upper half, with the shared boundary at height one. -/
def adjoinedMap (σ₀ σ₁ : ℝ → ℝ) (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output) (q : ChordInterval × ℝ) : A :=
  if q.2 ≤ 1 then nativeCollar σ₀ σ₁ clock u q else originalReadout u q

theorem adjoinedMap_eq_collar (σ₀ σ₁ : ℝ → ℝ) (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output)
    (q : ChordInterval × ℝ) (hq : q.2 ≤ 1) :
    adjoinedMap σ₀ σ₁ clock u q = nativeCollar σ₀ σ₁ clock u q :=
  if_pos hq

theorem adjoinedMap_eq_original (σ₀ σ₁ : ℝ → ℝ) (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output)
    (K : Set ((UnitSphere × UnitSphere) × N))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height σ₀ σ₁ (clock c)) K)
    (q : ChordInterval × ℝ) (hq : 1 ≤ q.2) :
    adjoinedMap σ₀ σ₁ clock u q = originalReadout u q := by
  by_cases h : q.2 ≤ 1
  · have heq : q.2 = 1 := le_antisymm h hq
    rcases q with ⟨c, t⟩
    dsimp only at heq
    subst t
    rw [adjoinedMap_eq_collar _ _ _ _ _ le_rfl]
    simpa only [originalReadout, sub_self, chordParameter, projIcc_left] using
      nativeCollar_one σ₀ σ₁ clock u K hlower c
  · exact if_neg h

theorem adjoinedMap_original (σ₀ σ₁ : ℝ → ℝ) (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output)
    (K : Set ((UnitSphere × UnitSphere) × N))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height σ₀ σ₁ (clock c)) K)
    (c t : ChordInterval) :
    adjoinedMap σ₀ σ₁ clock u (c, (t : ℝ) + 1) = u.map (c, t) := by
  rw [adjoinedMap_eq_original σ₀ σ₁ clock u K hlower _ (by linarith [t.property.1])]
  simp only [originalReadout, add_sub_cancel_right, chordParameter, projIcc_val]

theorem continuous_adjoinedMap {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : Continuous σ₀) (h₁ : Continuous σ₁)
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (K : Set ((UnitSphere × UnitSphere) × N))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height σ₀ σ₁ (clock c)) K) :
    Continuous (adjoinedMap σ₀ σ₁ clock u) := by
  have hc := continuous_nativeCollar h₀ h₁ hclock u
  have ho : Continuous (originalReadout u) :=
    u.map.continuous.comp
      (continuous_fst.prodMk (continuous_projIcc.comp (continuous_snd.sub continuous_const)))
  apply hc.if _ ho
  intro q hq
  have hclosed : IsClosed {q : ChordInterval × ℝ | q.2 ≤ 1} :=
    isClosed_le continuous_snd continuous_const
  have hle : q.2 ≤ 1 := by
    have hcq := hq.1
    rw [hclosed.closure_eq] at hcq
    exact hcq
  have heq : q.2 = 1 := by
    by_contra hn
    have hlt : q.2 < 1 := lt_of_le_of_ne hle hn
    have hi : q ∈ interior {q : ChordInterval × ℝ | q.2 ≤ 1} :=
      mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset ((isOpen_lt continuous_snd continuous_const).mem_nhds hlt)
          (fun _ hx ↦ hx.le))
    exact hq.2 hi
  rcases q with ⟨c, t⟩
  dsimp only at heq
  subst t
  simpa only [originalReadout, sub_self, chordParameter, projIcc_left] using
    nativeCollar_one σ₀ σ₁ clock u K hlower c

/-- The original square occupies the upper half of the collared square. -/
def upperHalf (t : ChordInterval) : ChordInterval :=
  ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

/-- The side band occupies the lower half of the collared square. -/
def lowerHalf (t : ChordInterval) : ChordInterval :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

/-- A continuous square formed from the literal collar and original map. -/
def collaredSquare {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : Continuous σ₀) (h₁ : Continuous σ₁)
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (K : Set ((UnitSphere × UnitSphere) × N))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height σ₀ σ₁ (clock c)) K) :
    C(ChordInterval × ChordInterval, A) where
  toFun q := adjoinedMap σ₀ σ₁ clock u (q.1, 2 * (q.2 : ℝ))
  continuous_toFun := (continuous_adjoinedMap h₀ h₁ hclock u K hlower).comp
    (continuous_fst.prodMk (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))

theorem collaredSquare_original {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : Continuous σ₀) (h₁ : Continuous σ₁)
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (K : Set ((UnitSphere × UnitSphere) × N))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height σ₀ σ₁ (clock c)) K)
    (c t : ChordInterval) :
    collaredSquare h₀ h₁ hclock u K hlower (c, upperHalf t) = u.map (c, t) := by
  change adjoinedMap σ₀ σ₁ clock u (c, 2 * (((t : ℝ) + 1) / 2)) = _
  rw [show 2 * (((t : ℝ) + 1) / 2) = (t : ℝ) + 1 by ring]
  exact adjoinedMap_original σ₀ σ₁ clock u K hlower c t

theorem collaredSquare_collar {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : Continuous σ₀) (h₁ : Continuous σ₁)
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (K : Set ((UnitSphere × UnitSphere) × N))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height σ₀ σ₁ (clock c)) K)
    (c t : ChordInterval) :
    collaredSquare h₀ h₁ hclock u K hlower (c, lowerHalf t) =
      nativeCollar σ₀ σ₁ clock u (c, (t : ℝ)) := by
  change adjoinedMap σ₀ σ₁ clock u (c, 2 * ((t : ℝ) / 2)) = _
  rw [show 2 * ((t : ℝ) / 2) = (t : ℝ) by ring]
  exact adjoinedMap_eq_collar σ₀ σ₁ clock u _ t.property.2

/-- The constructed full square has fixed lower support, the original
upper track, and both complete original end chords on its original half.
No endpoint, compact factor, continuation datum or solution is selected anew. -/
theorem exists_nativeCollaredSquare {σ₀ σ₁ : ℝ → ℝ}
    (h₀ : Continuous σ₀) (h₁ : Continuous σ₁)
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (K : Set ((UnitSphere × UnitSphere) × N))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height σ₀ σ₁ (clock c)) K) :
    ∃ v : C(ChordInterval × ChordInterval, A),
      (∀ c, v (c, chordStart) ∈ cobordismFixedBoundaryLower σ₀ K) ∧
      (∀ c, v (c, chordFinish) ∈ upper c) ∧
      (∀ c t, v (c, upperHalf t) = u.map (c, t)) ∧
      (∀ c t, v (c, lowerHalf t) = nativeCollar σ₀ σ₁ clock u (c, (t : ℝ))) ∧
      (∀ t, v (chordStart, upperHalf t) = output t) ∧
      (∀ t, v (chordFinish, upperHalf t) = input t) := by
  let v := collaredSquare h₀ h₁ hclock u K hlower
  have horiginal := collaredSquare_original h₀ h₁ hclock u K hlower
  have hcollar := collaredSquare_collar h₀ h₁ hclock u K hlower
  refine ⟨v, ?_, ?_, horiginal, hcollar, ?_, ?_⟩
  · intro c
    have hh : lowerHalf chordStart = chordStart := by
      apply Subtype.ext
      norm_num [lowerHalf]
    rw [← hh, hcollar]
    exact nativeCollar_zero_mem σ₀ σ₁ clock u K hlower c
  · intro c
    have hh : upperHalf chordFinish = chordFinish := by
      apply Subtype.ext
      norm_num [upperHalf]
    rw [← hh, horiginal]
    exact u.atUpper c
  · intro t
    exact (horiginal chordStart t).trans (u.atOutput t)
  · intro t
    exact (horiginal chordFinish t).trans (u.atInput t)

end JainFirst.Pairwise.NativeContinuationBoundaryCollar
