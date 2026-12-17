module

public import JainFirst.Floer.V4.PairExistence.RoundGraphGeometricGradedCoherentData
public import JainFirst.Floer.V5.Native.CoherentPolygonHamiltonianSeedParameters
public import JainFirst.Unconditional.Polygon.SelectedGeometry
public import JainFirst.Unconditional.Polygon.Spec.HeightWeight
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1

/-!
# The selected graph geometry `D⋆` (Gate 2, package G2-A2), version 1.4

This file fixes, once and for all, the selected datum of
`research/agents/gate2/SELECTED_GEOMETRY.md` §1 (v1.4) for a graph `G` with an enumeration `φ`
of the darts at each vertex (for a cubic graph `φ := PaperFaithful.incidentEnumeration G hc`).

* `selectedWeight G φ` (`δ⋆`): one weight below `1`, below the uniform index-parity threshold and
  below the threshold of the uniform height-pair facts (`HeightWeightFacts G φ δ⋆`, Spec/HeightWeight).
* `selectedRelativePair G φ`: the generic relative round-graph pair family of
  `V4.exists_roundGraphRelative_genericStripData` at `δ⋆`, with its chord gaps, its pair
  regularity, and (v1.4) an onto spatial chart at every nonstationary strip
  (`selectedRelativePair_spatialSurjective`). v1.4 also exposes the invertible end models at `δ⋆`
  (`selectedWeight_endModels`).
* `VertexSelfChoice G φ`: an admissible vertex self-pair datum (height Hamiltonian, `J₀` at both
  boundary times, round near its chords). The selected choice `selectedVertexChoice G φ` is the
  relative one (`relativeVertexChoice`, regular at `δ⋆`); `splitVertexChoice` (the `J₀` product
  datum) is the alternative, whose strip regularity is open.
* `selectedPair G φ` (`P⋆`): the vertex choice on `(vertex, vertex)`; the height pair
  `pair₀ := roundGraphHeightPairData G φ` (height Hamiltonian, `J₀` at every time) on the *height
  pairs* (`SelectedHeightAt`: the four torus pairs, Gate 7 R1, and a disjoint vertex/edge pair,
  N07); the relative family on every other pair, including the edge self pair.
* `selectedDegree G φ`: the oriented-intersection degree `roundGraphRelativeChordGeometricDegree`.
* `selectedSeed E`: the seed coefficients of `V5.Native.exists_polygonHamiltonianSeedParameters`
  on `Dart E → UnitSphere`. They depend on neither the labels nor the pair data.
* `selectedGeometry G φ a := blockSeedParameterGeometry (selectedSeed E) _
    (blockFloerGeometry (selectedPair G φ) J₀ hJ₀ (selectedDegree G φ)) a`, the literal `D⋆ a`.

Proved here for every seed parameter `a`: the specification fields `pairEnds`, `disjointZero`
and `finiteGenerators` (finiteness is a genuine `Fintype` built from nondegeneracy), the round
structure near every chord, index parity acceptance of every ordered pair at the selected
weight, and pair regularity acceptance of every pair that is not a height pair (twelve pairs:
both self pairs of the graph labels and the ten mixed pairs, the vertex/edge pair when it is not
disjoint) and of a disjoint pair. The torus pairs are reduced to a surjectivity input in
`Spec/PairRegularity.lean`.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.Polygon

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Label" => Option V2.Label
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fₛ" => sphereProductForm (Dart E)
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "J₀" => potentialProductStructure (Dart E)
local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "Λ" => V5.Native.HamiltonianSeedParameters

/-! ### The relative family and the selected weight -/

/-- The relative family at one weight below `1`, below the uniform parity threshold and below
the threshold of the uniform height-pair facts, with its regularity, its round ends, the
uniform index parity at that weight, and (v1.4) an onto spatial chart at every nonstationary
strip (the retained genericity witness of `V4.exists_roundGraphRelative_genericStripData`). -/
theorem selectedRelativeData_exists :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (HeightWeightFacts G φ δ ∧ HeightEndRateFacts G φ δ) ∧
      ∃ (pair : Label → Label → StripData (I := Iₛ) Fₛ)
        (_ : ∀ X Y, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
        (gap : ∀ X Y, HamiltonianChord (pair X Y) (L X) (L Y) → ℝ),
        RoundGraphChordGraphNeighborhoods G pair ∧
        (∀ X Y, PairRegularityAcceptance (pair X Y) (L₀ := L X) (L₁ := L Y) hσ
          (B X) (B Y) 4 δ (chordFlow (pair X Y) 0) (gap X Y)) ∧
        (∀ X Y x, (pair X Y).complexStructure.tangentEndomorphism (0, x) =
            (J₀).toEndomorphism x ∧
          (pair X Y).complexStructure.tangentEndomorphism (1, x) = (J₀).toEndomorphism x) ∧
        (∀ (pair' : Label → Label → StripData (I := Iₛ) Fₛ)
          (hH' : ∀ X Y, (pair' X Y).hamiltonian = (pair₀ X Y).hamiltonian),
          RoundGraphChordGraphNeighborhoods G pair' → ∀ X Y,
            PairIndexParityAcceptance (pair' X Y) (L₀ := L X) (L₁ := L Y) (B X) (B Y) 4 δ
              (roundGraphRelativeChordGeometricDegree G φ X Y (pair' X Y) (hH' X Y))) ∧
        ∀ X Y (input output : HamiltonianChord (pair X Y) (L X) (L Y))
          (u : Strip (pair X Y) input output), u.Nonstationary →
          SpatialChartAt G φ pair X Y u δ (fun _ D₀ ↦ Function.Surjective D₀) := by
  obtain ⟨εP, hεP, hParity⟩ := exists_roundGraphRelativePair_uniform_spatialIndexParityAcceptance G φ
  obtain ⟨εH, hεH, hFacts⟩ := exists_heightWeightFacts G φ
  obtain ⟨εR, hεR, hRate⟩ := exists_heightEndRateFacts G φ
  obtain ⟨δ, hδ, hSmall, _collars, _hInterior, family, hRoundAll, a, hRound, ⟨gap, hGap, hDecay⟩,
      hRegular⟩ :=
    exists_roundGraphRelative_genericStripData G φ (lt_min one_pos (lt_min hεP (lt_min hεH hεR)))
  have hW : HeightWeightFacts G φ δ :=
    hFacts δ hδ (hSmall.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))
  have hR : HeightEndRateFacts G φ δ :=
    hRate δ (hSmall.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))
  have hH : ∀ X Y, ((family X Y).data a).hamiltonian = (pair₀ X Y).hamiltonian :=
    fun X Y ↦ (family X Y).sameHamiltonian a
  have hSurj : ∀ X Y (input output : HamiltonianChord ((family X Y).data a) (L X) (L Y))
      (u : Strip ((family X Y).data a) input output), u.Nonstationary →
      SpatialChartAt G φ (fun X Y ↦ (family X Y).data a) X Y u δ (fun _ D₀ ↦ Function.Surjective D₀) := by
    intro X Y input output u hu
    obtain ⟨r⟩ := hRegular X Y input output u hu
    exact spatialChartAt_surjective_of_stripRegular G φ hδ hW family a hRound r
  exact ⟨δ, hδ, hSmall.trans_le (min_le_left _ _), ⟨hW, hR⟩,
    fun X Y ↦ (family X Y).data a, hH, gap, hRound,
    pairRegularityAcceptance_of_spatialSurjective G φ hδ hW _ hH hRound gap hGap hDecay hSurj,
    fun X Y x ↦ ⟨(family X Y).endTime_round G φ a (Or.inl rfl) x,
      (family X Y).endTime_round G φ a (Or.inr rfl) x⟩,
    fun pair' hH' hRound' ↦ hParity pair' hH' hRound' δ hδ
      (hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))), hSurj⟩

/-- The selected weight `δ⋆` (also the weight of the Banach completions, `0 < δ⋆ < gap`). -/
def selectedWeight : ℝ := (selectedRelativeData_exists G φ).choose

/-- The regular relative round-graph pair family. -/
def selectedRelativePair : Label → Label → StripData (I := Iₛ) Fₛ :=
  (selectedRelativeData_exists G φ).choose_spec.2.2.2.choose

theorem selectedRelativePair_hamiltonian (X Y : Label) :
    (selectedRelativePair G φ X Y).hamiltonian = (pair₀ X Y).hamiltonian :=
  (selectedRelativeData_exists G φ).choose_spec.2.2.2.choose_spec.choose X Y

/-- The chord gaps of the relative family. -/
def selectedRelativeGap (X Y : Label) :
    HamiltonianChord (selectedRelativePair G φ X Y) (L X) (L Y) → ℝ :=
  (selectedRelativeData_exists G φ).choose_spec.2.2.2.choose_spec.choose_spec.choose X Y

theorem selectedWeight_pos : 0 < selectedWeight G φ :=
  (selectedRelativeData_exists G φ).choose_spec.1

theorem selectedWeight_lt_one : selectedWeight G φ < 1 :=
  (selectedRelativeData_exists G φ).choose_spec.2.1

/-- The uniform height-pair facts hold at the selected weight. -/
theorem selectedWeight_heightWeightFacts : HeightWeightFacts G φ (selectedWeight G φ) :=
  (selectedRelativeData_exists G φ).choose_spec.2.2.1.1

/-- **(v1.5) The end-rate clause at the selected weight**: some `γ > δ⋆` bounds the `C¹` decay rate
of every half-strip end of every height chord from below (`Recover.HeightHalfStripRate`). -/
theorem selectedWeight_heightEndRateFacts : HeightEndRateFacts G φ (selectedWeight G φ) :=
  (selectedRelativeData_exists G φ).choose_spec.2.2.1.2

/-- **Invertible constant end models at `δ⋆`** (v1.4, for centre Fredholmness): every height chord
has a normalized chart in which both boundary supports are linear, `J₀` is the constant model
principal, and the constant model operator is invertible on the weighted completion at the
selected weight (`V4.exists_roundGraphHeight_uniform_normalizedEndModels` at `δ⋆`), and (last
component, node `cap-degree`) on an interval `|ν| < ε` with `δ⋆ < ε`. -/
theorem selectedWeight_endModels (X Y : Label)
    (g : HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y)) :
    ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) Mₛ
        (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
      (hx : g.val chordStart ∈ ψ.source)
      (c : Native.StripAnalysis.StripTransverseModel (Dart E → EuclideanSpace ℝ (Fin 2))),
      ψ (g.val chordStart) = 0 ∧
      partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel Iₛ (g.val chordStart) ∧
      ψ.toOpenPartialHomeomorph.IsImage (L X) c.lowerPlane ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow (pair₀ X Y) 0 1 ⁻¹' L Y) c.upperPlane ∧
      (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0 ∧
      (Native.Slice.Block.stripConstantPrincipal (c.principal 0) (selectedWeight G φ)
        c.planes 4).IsInvertible ∧
      ∃ ε > selectedWeight G φ, ∀ ν : ℝ, |ν| < ε →
        (Native.Slice.Block.stripConstantPrincipal (c.principal 0) ν c.planes 4).IsInvertible :=
  (selectedWeight_heightWeightFacts G φ).2.2.2.2.2.1 X Y g

/-- **The standard base pair is invertible on an interval around `δ⋆`** (node `cap-degree`, clause (j) of
`HeightWeightFacts`): some `ε > δ⋆` with `standardBaseOperator (card (Dart E)) ν` invertible for `|ν| < ε`. -/
theorem selectedWeight_standardBase :
    ∃ ε > selectedWeight G φ, ∀ ν : ℝ, |ν| < ε →
      (standardBaseOperator (Fintype.card (Dart E)) ν).IsInvertible :=
  (selectedWeight_heightWeightFacts G φ).2.2.2.2.2.2.2.2

private theorem selectedRelative_spec :
    RoundGraphChordGraphNeighborhoods G (selectedRelativePair G φ) ∧
    (∀ X Y, PairRegularityAcceptance (selectedRelativePair G φ X Y) (L₀ := L X) (L₁ := L Y) hσ
      (B X) (B Y) 4 (selectedWeight G φ) (chordFlow (selectedRelativePair G φ X Y) 0)
      (selectedRelativeGap G φ X Y)) ∧
    (∀ X Y x, (selectedRelativePair G φ X Y).complexStructure.tangentEndomorphism (0, x) =
        (J₀).toEndomorphism x ∧
      (selectedRelativePair G φ X Y).complexStructure.tangentEndomorphism (1, x) =
        (J₀).toEndomorphism x) ∧
    (∀ (pair' : Label → Label → StripData (I := Iₛ) Fₛ)
      (hH' : ∀ X Y, (pair' X Y).hamiltonian = (pair₀ X Y).hamiltonian),
      RoundGraphChordGraphNeighborhoods G pair' → ∀ X Y,
        PairIndexParityAcceptance (pair' X Y) (L₀ := L X) (L₁ := L Y) (B X) (B Y) 4
          (selectedWeight G φ)
          (roundGraphRelativeChordGeometricDegree G φ X Y (pair' X Y) (hH' X Y))) ∧
    ∀ X Y (input output : HamiltonianChord (selectedRelativePair G φ X Y) (L X) (L Y))
      (u : Strip (selectedRelativePair G φ X Y) input output), u.Nonstationary →
      SpatialChartAt G φ (selectedRelativePair G φ) X Y u (selectedWeight G φ)
        (fun _ D₀ ↦ Function.Surjective D₀) :=
  (selectedRelativeData_exists G φ).choose_spec.2.2.2.choose_spec.choose_spec.choose_spec

/-- **Onto spatial charts of the relative family** (v1.4): at every nonstationary strip of every
relative pair, a spatial Fredholm chart at `δ⋆` with onto linearization. -/
theorem selectedRelativePair_spatialSurjective (X Y : Label)
    (input output : HamiltonianChord (selectedRelativePair G φ X Y) (L X) (L Y))
    (u : Strip (selectedRelativePair G φ X Y) input output) (hu : u.Nonstationary) :
    SpatialChartAt G φ (selectedRelativePair G φ) X Y u (selectedWeight G φ)
      (fun _ D₀ ↦ Function.Surjective D₀) :=
  (selectedRelative_spec G φ).2.2.2.2 X Y input output u hu

/-! ### The vertex self-pair choice -/

/-- **An admissible datum for the vertex self pair**: the selected height Hamiltonian, `J₀` at both
boundary times, `J₀` on an open neighbourhood of every chord graph. These are the named
hypotheses every theorem about `P⋆` uses; strip regularity is the separate predicate
`VertexSelfChoice.Regular`. -/
structure VertexSelfChoice where
  /-- The pair datum on `(vertex, vertex)`. -/
  data : StripData (I := Iₛ) Fₛ
  /-- The selected height Hamiltonian. -/
  hamiltonian : data.hamiltonian = (pair₀ (some .vertex) (some .vertex)).hamiltonian
  /-- `J₀` at both boundary times. -/
  ends : ∀ x : Mₛ, data.complexStructure.tangentEndomorphism (0, x) = (J₀).toEndomorphism x ∧
    data.complexStructure.tangentEndomorphism (1, x) = (J₀).toEndomorphism x
  /-- `J₀` near every chord graph. -/
  round : ∀ g : HamiltonianChord data (L (some .vertex)) (L (some .vertex)),
    ∃ U : Set (ℝ × Mₛ), IsOpen U ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (t, g.val (chordParameter t)) ∈ U) ∧
      ∀ p ∈ U, data.complexStructure.tangentEndomorphism p = (J₀).toEndomorphism p.2

/-- Strip regularity of a vertex choice at the selected weight. -/
@[expose] def VertexSelfChoice.Regular (c : VertexSelfChoice G φ) : Prop :=
  ∃ gap : HamiltonianChord c.data (L (some .vertex)) (L (some .vertex)) → ℝ,
    PairRegularityAcceptance c.data (L₀ := L (some .vertex)) (L₁ := L (some .vertex)) hσ
      (B (some .vertex)) (B (some .vertex)) 4 (selectedWeight G φ) (chordFlow c.data 0) gap

/-- The relative (non-split, regular) vertex choice. -/
def relativeVertexChoice : VertexSelfChoice G φ where
  data := selectedRelativePair G φ (some .vertex) (some .vertex)
  hamiltonian := selectedRelativePair_hamiltonian G φ _ _
  ends := (selectedRelative_spec G φ).2.2.1 _ _
  round := (selectedRelative_spec G φ).1 _ _

/-- The relative vertex choice is regular at `δ⋆`. -/
theorem relativeVertexChoice_regular : (relativeVertexChoice G φ).Regular :=
  ⟨selectedRelativeGap G φ _ _, (selectedRelative_spec G φ).2.1 _ _⟩

/-- The split vertex choice: the height pair itself (`J₀` at every time; Gate 6 R2 holds for it).
Its strip regularity is OPEN (trine factors, see the state file). -/
def splitVertexChoice : VertexSelfChoice G φ where
  data := pair₀ (some .vertex) (some .vertex)
  hamiltonian := rfl
  ends x := ⟨roundGraphHeightPairData_complexStructure G φ _ _ 0 x,
    roundGraphHeightPairData_complexStructure G φ _ _ 1 x⟩
  round _ := ⟨univ, isOpen_univ, fun _ _ ↦ mem_univ _,
    fun p _ ↦ roundGraphHeightPairData_complexStructure G φ _ _ p.1 p.2⟩

/-- **The selected vertex choice** (v1.3: the relative one). -/
def selectedVertexChoice : VertexSelfChoice G φ := relativeVertexChoice G φ

/-- The selected vertex choice is regular at `δ⋆`. -/
theorem selectedVertexChoice_regular : (selectedVertexChoice G φ).Regular := by
  unfold selectedVertexChoice
  exact relativeVertexChoice_regular G φ

/-- The selected vertex choice is the relative vertex self pair (v1.4, named fact). -/
theorem selectedVertexChoice_data :
    (selectedVertexChoice G φ).data = selectedRelativePair G φ (some .vertex) (some .vertex) := by
  unfold selectedVertexChoice relativeVertexChoice
  rfl

/-! ### The selected pair data -/

/-- The disjoint case of N07 at `(X, Y)`: the vertex/edge pair, with disjoint constraints. -/
@[expose] def SelectedDisjointAt (X Y : Label) : Prop :=
  X = some .vertex ∧ Y = some .edge ∧ ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty

/-- The ordered pairs on which `P⋆` is the height pair: the four torus pairs (both decorations
equal to the torus) and a disjoint vertex/edge pair. -/
@[expose] def SelectedHeightAt (X Y : Label) : Prop :=
  (V2.decoration X = .torus ∧ V2.decoration Y = .torus) ∨ SelectedDisjointAt G X Y

omit [Fintype V] in
/-- The vertex self pair is not a height pair. -/
theorem not_vertexSelf_of_heightAt {X Y : Label} (h : SelectedHeightAt G X Y) :
    ¬ (X = some .vertex ∧ Y = some .vertex) := by
  rintro ⟨rfl, rfl⟩
  rcases h with ⟨h, _⟩ | ⟨_, h, _⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- **The selected pair data `P⋆`.** -/
def selectedPair (X Y : Label) : StripData (I := Iₛ) Fₛ := by
  classical
  exact if X = some .vertex ∧ Y = some .vertex then (selectedVertexChoice G φ).data
    else if SelectedHeightAt G X Y then pair₀ X Y else selectedRelativePair G φ X Y

/-- The vertex self pair is the selected vertex choice. -/
theorem selectedPair_vertexSelf :
    selectedPair G φ (some .vertex) (some .vertex) = (selectedVertexChoice G φ).data := by
  classical
  simp only [selectedPair, and_self, ↓reduceIte]

theorem selectedPair_of_heightAt {X Y : Label} (h : SelectedHeightAt G X Y) :
    selectedPair G φ X Y = pair₀ X Y := by
  classical
  simp only [selectedPair, not_vertexSelf_of_heightAt G h, h, ↓reduceIte]

theorem selectedPair_of_not_heightAt {X Y : Label} (h : ¬ SelectedHeightAt G X Y)
    (hv : ¬ (X = some .vertex ∧ Y = some .vertex)) :
    selectedPair G φ X Y = selectedRelativePair G φ X Y := by
  classical
  simp only [selectedPair, hv, h, ↓reduceIte]

/-- The edge self pair is the relative pair (v1.3). -/
theorem selectedPair_edgeSelf :
    selectedPair G φ (some .edge) (some .edge) = selectedRelativePair G φ (some .edge) (some .edge) := by
  refine selectedPair_of_not_heightAt G φ ?_ ?_
  · rintro (⟨h, _⟩ | ⟨h, _, _⟩)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rintro ⟨h, _⟩
    exact absurd h (by decide)

/-- Gate 7 R1: the four torus pairs are the height pairs. -/
theorem selectedPair_torus {X Y : Label} (hX : V2.decoration X = .torus)
    (hY : V2.decoration Y = .torus) : selectedPair G φ X Y = pair₀ X Y :=
  selectedPair_of_heightAt G φ (Or.inl ⟨hX, hY⟩)

/-- N07: a disjoint vertex/edge pair is the height pair, whose Hamiltonian is zero. -/
theorem selectedPair_of_disjoint (h : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty) :
    selectedPair G φ (some .vertex) (some .edge) = pair₀ (some .vertex) (some .edge) :=
  selectedPair_of_heightAt G φ (Or.inr ⟨rfl, rfl, h⟩)

/-- Every selected pair carries the selected height Hamiltonian. -/
theorem selectedPair_hamiltonian (X Y : Label) :
    (selectedPair G φ X Y).hamiltonian = (pair₀ X Y).hamiltonian := by
  by_cases hv : X = some .vertex ∧ Y = some .vertex
  · obtain ⟨rfl, rfl⟩ := hv
    rw [selectedPair_vertexSelf]
    exact (selectedVertexChoice G φ).hamiltonian
  by_cases h : SelectedHeightAt G X Y
  · rw [selectedPair_of_heightAt G φ h]
  · rw [selectedPair_of_not_heightAt G φ h hv]
    exact selectedRelativePair_hamiltonian G φ X Y

/-- On a height pair the selected structure is `J₀` at every time. -/
theorem selectedPair_structure_of_heightAt {X Y : Label} (h : SelectedHeightAt G X Y)
    (t : ℝ) (x : Mₛ) :
    (selectedPair G φ X Y).complexStructure.tangentEndomorphism (t, x) =
      (J₀).toEndomorphism x := by
  rw [selectedPair_of_heightAt G φ h]
  exact roundGraphHeightPairData_complexStructure G φ X Y t x

/-- Every selected pair structure equals `J₀` at both boundary times. -/
theorem selectedPair_ends (X Y : Label) (x : Mₛ) :
    (selectedPair G φ X Y).complexStructure.tangentEndomorphism (0, x) =
        (J₀).toEndomorphism x ∧
      (selectedPair G φ X Y).complexStructure.tangentEndomorphism (1, x) =
        (J₀).toEndomorphism x := by
  by_cases hv : X = some .vertex ∧ Y = some .vertex
  · obtain ⟨rfl, rfl⟩ := hv
    rw [selectedPair_vertexSelf]
    exact (selectedVertexChoice G φ).ends x
  by_cases h : SelectedHeightAt G X Y
  · exact ⟨selectedPair_structure_of_heightAt G φ h 0 x,
      selectedPair_structure_of_heightAt G φ h 1 x⟩
  · rw [selectedPair_of_not_heightAt G φ h hv]
    exact (selectedRelative_spec G φ).2.2.1 X Y x

/-- The selected degree: the oriented-intersection grading of the selected chords. -/
def selectedDegree (X Y : Label) :
    HamiltonianChord (selectedPair G φ X Y) (L X) (L Y) → ZMod 2 :=
  roundGraphRelativeChordGeometricDegree G φ X Y (selectedPair G φ X Y)
    (selectedPair_hamiltonian G φ X Y)

/-- The finite chord bases of the selected pairs, built from nondegeneracy of the height
chords (`roundGraphHeightPairGenerators`), not from a cardinality. -/
@[instance_reducible] def selectedPairGenerators (X Y : Label) :
    Fintype (HamiltonianChord (selectedPair G φ X Y) (L X) (L Y)) :=
  roundGraphRelativePairGenerators G φ (selectedPair G φ) (selectedPair_hamiltonian G φ) X Y

omit [Fintype V] in
/-- Roundness near the chords of one pair is transported along an equality of pair data. -/
private theorem roundNear_of_eq {P Q : StripData (I := Iₛ) Fₛ} (h : P = Q) {X Y : Label}
    (hQ : ∀ g : HamiltonianChord Q (L X) (L Y), ∃ U : Set (ℝ × Mₛ), IsOpen U ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (t, g.val (chordParameter t)) ∈ U) ∧
      ∀ p ∈ U, Q.complexStructure.tangentEndomorphism p = (J₀).toEndomorphism p.2) :
    ∀ g : HamiltonianChord P (L X) (L Y), ∃ U : Set (ℝ × Mₛ), IsOpen U ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (t, g.val (chordParameter t)) ∈ U) ∧
      ∀ p ∈ U, P.complexStructure.tangentEndomorphism p = (J₀).toEndomorphism p.2 := by
  subst h
  exact hQ

/-- The selected pairs are round on open neighbourhoods of their chord graphs. -/
theorem selectedPair_roundNeighborhoods :
    RoundGraphChordGraphNeighborhoods G (selectedPair G φ) := by
  unfold RoundGraphChordGraphNeighborhoods
  intro X Y
  by_cases hv : X = some .vertex ∧ Y = some .vertex
  · obtain ⟨rfl, rfl⟩ := hv
    exact roundNear_of_eq G (selectedPair_vertexSelf G φ) (selectedVertexChoice G φ).round
  by_cases h : SelectedHeightAt G X Y
  · exact fun _ ↦ ⟨univ, isOpen_univ, fun _ _ ↦ mem_univ _,
      fun p _ ↦ selectedPair_structure_of_heightAt G φ h p.1 p.2⟩
  · exact roundNear_of_eq G (selectedPair_of_not_heightAt G φ h hv)
      ((selectedRelative_spec G φ).1 X Y)

/-- **Index parity acceptance of every selected pair** for the selected degree, at the
selected weight (both branches, including the height pairs). -/
theorem selectedPair_indexParityAcceptance (X Y : Label) :
    PairIndexParityAcceptance (selectedPair G φ X Y) (L₀ := L X) (L₁ := L Y) (B X) (B Y) 4
      (selectedWeight G φ) (selectedDegree G φ X Y) :=
  (selectedRelative_spec G φ).2.2.2.1 (selectedPair G φ) (selectedPair_hamiltonian G φ)
    (selectedPair_roundNeighborhoods G φ) X Y

private theorem regularityAcceptance_of_eq {P Q : StripData (I := Iₛ) Fₛ} (h : P = Q)
    {X Y : Label} {δ : ℝ} {gap : HamiltonianChord Q (L X) (L Y) → ℝ}
    (hQ : PairRegularityAcceptance Q (L₀ := L X) (L₁ := L Y) hσ (B X) (B Y) 4 δ
      (chordFlow Q 0) gap) :
    ∃ gap' : HamiltonianChord P (L X) (L Y) → ℝ,
      PairRegularityAcceptance P (L₀ := L X) (L₁ := L Y) hσ (B X) (B Y) 4 δ
        (chordFlow P 0) gap' := by
  subst h
  exact ⟨gap, hQ⟩

/-- **Pair regularity acceptance of every selected pair that is not a height pair** (both graph
self pairs, through the selected vertex choice and the relative family, and the mixed pairs), at
the selected weight. -/
theorem selectedPair_regularityAcceptance_of_not_heightAt {X Y : Label}
    (h : ¬ SelectedHeightAt G X Y) :
    ∃ gap : HamiltonianChord (selectedPair G φ X Y) (L X) (L Y) → ℝ,
      PairRegularityAcceptance (selectedPair G φ X Y) (L₀ := L X) (L₁ := L Y) hσ (B X) (B Y) 4
        (selectedWeight G φ) (chordFlow (selectedPair G φ X Y) 0) gap := by
  by_cases hv : X = some .vertex ∧ Y = some .vertex
  · obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨gap, hgap⟩ := selectedVertexChoice_regular G φ
    exact regularityAcceptance_of_eq G φ (selectedPair_vertexSelf G φ) hgap
  · exact regularityAcceptance_of_eq G φ (selectedPair_of_not_heightAt G φ h hv)
      ((selectedRelative_spec G φ).2.1 X Y)

/-- On a disjoint vertex/edge pair there are no selected chords. -/
theorem isEmpty_selectedPair_of_disjoint
    (h : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty) :
    IsEmpty (HamiltonianChord (selectedPair G φ (some .vertex) (some .edge))
      (L (some .vertex)) (L (some .edge))) := by
  rw [selectedPair_of_disjoint G φ h]
  exact isEmpty_chords_of_zero_of_disjoint _
    ((roundGraphHeightPairData_zero_iff G φ _ _).2 h) h

/-- **Pair regularity acceptance of the disjoint vertex/edge pair** (no chords). -/
theorem selectedPair_regularityAcceptance_of_disjoint
    (h : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty) :
    ∃ gap : HamiltonianChord (selectedPair G φ (some .vertex) (some .edge))
        (L (some .vertex)) (L (some .edge)) → ℝ,
      PairRegularityAcceptance (selectedPair G φ (some .vertex) (some .edge))
        (L₀ := L (some .vertex)) (L₁ := L (some .edge)) hσ (B (some .vertex)) (B (some .edge)) 4
        (selectedWeight G φ) (chordFlow (selectedPair G φ (some .vertex) (some .edge)) 0) gap := by
  have he := isEmpty_selectedPair_of_disjoint G φ h
  have hp := selectedPair_of_disjoint G φ h
  refine ⟨fun _ ↦ 1, ?_, selectedWeight_pos G φ, graphBranes_valid G φ _, graphBranes_valid G φ _,
    NativeInterface.V2.graphBranes_support G φ _, NativeInterface.V2.graphBranes_support G φ _,
    ?_, fun g ↦ he.elim g, fun g ↦ he.elim g, fun g ↦ he.elim g, fun g ↦ he.elim g⟩
  · norm_num [NativeInterface.AdmissibleExponent]
  · rw [hp]
    exact roundGraphHeightPairData_nativeNondegenerate G φ _ _

/-! ### The seed coefficients -/

/-- The selected seed coefficients `κ⋆ r z x : Λ →L ℂ →L ℝ` of the existing transversality
engine `V5.Native.exists_polygonHamiltonianSeedParameters` on the sphere product (label and
pair independent). -/
def selectedSeedCoefficient (E : Type) [Fintype E] (r : ℕ) (z : ℂ) (x : Dart E → UnitSphere) :
    Λ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (V5.Native.exists_polygonHamiltonianSeedParameters (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere)).choose_spec.choose_spec.choose r (z, x)

theorem selectedSeedCoefficient_smooth (E : Type) [Fintype E] (r : ℕ) :
    ContMDiff (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ, Λ →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞
      (fun q : ℂ × (Dart E → UnitSphere) ↦ selectedSeedCoefficient E r q.1 q.2) :=
  (V5.Native.exists_polygonHamiltonianSeedParameters (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere)).choose_spec.choose_spec.choose_spec.2.1 r

/-- The selected seed family `η⋆ r a z x := κ⋆ r z x a`. -/
def selectedSeed (E : Type) [Fintype E] (r : ℕ) (a : Λ) (z : ℂ) (x : Dart E → UnitSphere) :
    ℂ →L[ℝ] ℝ :=
  selectedSeedCoefficient E r z x a

theorem selectedSeed_smooth (E : Type) [Fintype E] (r : ℕ) (v : ℂ) :
    ContMDiff (𝓘(ℝ, Λ).prod (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E)))) 𝓘(ℝ) ∞
      (fun p : Λ × ℂ × (Dart E → UnitSphere) ↦ selectedSeed E r p.1 p.2.1 p.2.2 v) :=
  blockSeedParameterCoefficients_smooth_of_CLM (selectedSeedCoefficient E)
    (selectedSeedCoefficient_smooth E) r v

/-! ### The selected geometry `D⋆` -/

/-- The block geometry over the selected pair data (no seed). -/
@[expose] def selectedBlockGeometry : FloerGeometry (form := Fₛ) (V2.decoratedLabels G) :=
  blockFloerGeometry (selectedPair G φ) J₀ hJ₀ (selectedDegree G φ)

/-- **The selected geometry `D⋆ a`** for a seed parameter `a`. The final datum is
`selectedGeometry G φ a⋆` for the generic parameter `a⋆` of package G2-E. -/
@[expose] def selectedGeometry (a : Λ) : FloerGeometry (form := Fₛ) (V2.decoratedLabels G) :=
  blockSeedParameterGeometry (selectedSeed E) (selectedSeed_smooth E) (selectedBlockGeometry G φ) a

/-- `D⋆ a` is literally the block-seed geometry of the selected data (Gate 3). -/
theorem selectedGeometry_eq (a : Λ) :
    selectedGeometry G φ a = blockSeedParameterGeometry (selectedSeed E) (selectedSeed_smooth E)
      (blockFloerGeometry (selectedPair G φ) J₀ hJ₀ (selectedDegree G φ)) a := by
  unfold selectedGeometry selectedBlockGeometry
  rfl

/-- The seed does not change the pair data (Gate 6 R5). -/
theorem selectedGeometry_pairData (a : Λ) :
    (selectedGeometry G φ a).pairData = selectedPair G φ := by
  rw [selectedGeometry_eq, blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_pairData,
    blockFloerGeometry_pairData]

/-- The selected chord type is the chord type of the selected pair. -/
theorem selectedGeometry_generators (a : Λ) (X Y : Label) :
    (selectedGeometry G φ a).Generators X Y =
      HamiltonianChord (selectedPair G φ X Y) (L X) (L Y) := by
  change HamiltonianChord ((selectedGeometry G φ a).pairData X Y) (L X) (L Y) = _
  rw [selectedGeometry_pairData]

/-- Spec field `pairEnds`. -/
theorem selectedGeometry_pairEnds (a : Λ) (X Y : Label) (x : Mₛ) :
    ((selectedGeometry G φ a).pairData X Y).complexStructure.tangentEndomorphism (0, x) =
        (J₀).toEndomorphism x ∧
      ((selectedGeometry G φ a).pairData X Y).complexStructure.tangentEndomorphism (1, x) =
        (J₀).toEndomorphism x := by
  rw [selectedGeometry_pairData]
  exact selectedPair_ends G φ X Y x

/-- Spec field `disjointZero` (N07). -/
theorem selectedGeometry_disjointZero (a : Λ) :
    V4.DisjointPairHamiltonian G (selectedGeometry G φ a) := by
  unfold V4.DisjointPairHamiltonian
  intro h t x
  rw [selectedGeometry_pairData, selectedPair_of_disjoint G φ h]
  exact (roundGraphHeightPairData_zero_iff G φ (some .vertex) (some .edge)).2 h t x

/-- The selected chord bases, for every seed parameter. -/
@[instance_reducible] def selectedGeometryGenerators (a : Λ) (X Y : Label) :
    Fintype ((selectedGeometry G φ a).Generators X Y) := by
  rw [selectedGeometry_generators]
  exact selectedPairGenerators G φ X Y

/-- Spec field `finiteGenerators`. -/
theorem selectedGeometry_finiteGenerators (a : Λ) (X Y : Label) :
    Finite ((selectedGeometry G φ a).Generators X Y) :=
  @Finite.of_fintype _ (selectedGeometryGenerators G φ a X Y)

end JainFirst.Unconditional.Polygon
