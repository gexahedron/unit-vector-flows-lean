module

public import JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-!
# The geometric inputs of the selected height-flow strip chart

The spatial chart uses the actual compactified map, its finite-strip
smoothness, and its two graph boundary constraints. These are
independent of the Cauchy–Riemann equation.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype E] (G : Graph V E) (X Y : Option V2.Label)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "L" X => V2.decoratedLabels G X
local notation "hω" => sphereProductForm_isSymplectic D

/-- The actual compactified geometry needed from a graph strip. -/
structure HeightGraphStripMap where
  map : C(Square, P)
  smooth : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap map) closedStrip
  atLower : ∀ s, map (s, chordStart) ∈ L X
  atUpper : ∀ s, map (s, chordFinish) ∈ L Y

/-- Any actual native strip on the two graph supports gives this geometric
input, including for a different jointly smooth almost complex family. -/
def HeightGraphStripMap.ofStrip {P₀ : StripData (sphereProductForm (Dart E))}
    {input output : HamiltonianChord P₀ (L X) (L Y)} (u : Strip P₀ input output) :
    HeightGraphStripMap G X Y :=
  ⟨u.map, u.smooth, u.atLower, u.atUpper⟩

variable [Fintype V] (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (u : HeightGraphStripMap G X Y)

local notation "A" => roundGraphHeightPairData G φ X Y

/-- Apply the selected reversed time map to the actual compactified map. -/
@[expose] def heightGraphStripStraightenedMap : C(Square, P) :=
  ⟨fun q ↦ chordFlow A (q.2 : ℝ) 0 (u.map q),
    (chordFlow_contMDiff A (hω).isNondegenerate).continuous.comp
      (((continuous_subtype_val.comp continuous_snd).prodMk continuous_const).prodMk u.map.continuous)⟩

theorem heightGraphStripStraightenedMap_apply (q : Square) :
    heightGraphStripStraightenedMap G X Y φ u q = chordFlow A (q.2 : ℝ) 0 (u.map q) := by rfl

theorem heightGraphStripStraightenedMap_forward (q : Square) :
    chordFlow A 0 (q.2 : ℝ) (heightGraphStripStraightenedMap G X Y φ u q) = u.map q := by
  rw [heightGraphStripStraightenedMap_apply, chordFlow_trans A (hω).isNondegenerate, chordFlow_self]

theorem heightGraphStripStraightenedMap_smooth :
    ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞
      (stripMap (heightGraphStripStraightenedMap G X Y φ u)) closedStrip := by
  have ht : ContMDiff 𝓘(ℝ, Point) 𝓘(ℝ) ∞ (Prod.snd : Point → ℝ) :=
    contDiff_snd.contMDiff
  refine ((chordFlow_contMDiff A (hω).isNondegenerate).comp_contMDiffOn
    (((ht.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffOn).prodMk u.smooth)).congr ?_
  intro z hz
  change chordFlow A (chordParameter z.2 : ℝ) 0 (stripMap u.map z) =
    chordFlow A z.2 0 (stripMap u.map z)
  rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]

theorem heightGraphStripStraightenedMap_lower (s : ChordInterval) :
    heightGraphStripStraightenedMap G X Y φ u (s, chordStart) ∈ L X := by
  rw [heightGraphStripStraightenedMap_apply]
  change chordFlow A 0 0 (u.map (s, chordStart)) ∈ L X
  rw [chordFlow_self]
  exact u.atLower s

theorem heightGraphStripStraightenedMap_upper (s : ChordInterval) :
    chordFlow A 0 1 (heightGraphStripStraightenedMap G X Y φ u (s, chordFinish)) ∈ L Y := by
  rw [heightGraphStripStraightenedMap_forward G X Y φ u (s, chordFinish)]
  exact u.atUpper s

/-- The exact simultaneous rotation field for the straightened geometric
input, with no equation-dependent requirement. -/
theorem exists_heightGraphStripProductTransport :
    Nonempty (StripProductTransport (heightGraphStripStraightenedMap G X Y φ u)) :=
  exists_stripProductTransport _ (heightGraphStripStraightenedMap_smooth G X Y φ u)

end JainFirst.Floer.V4
