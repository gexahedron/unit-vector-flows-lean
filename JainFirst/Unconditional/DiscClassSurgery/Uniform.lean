module

public import JainFirst.Unconditional.DiscClassSurgery.Ordinary
public import JainFirst.Unconditional.DiscClassSurgery.Trine
public import JainFirst.Floer.StripLongitudinalShift

/-!
# Node-independent neighbourhood forms by translation covariance

The published compactified preglue is translation covariant in its node: shifting the length
coordinate by `node' - node` carries `compactifiedMap hω d node' hε` to
`compactifiedMap hω d node hε` (`compactifiedMap_lengthShift`; the ends are fixed and at finite
points the side coordinate depends only on `s - node`). The genuine longitudinal translate of a
native strip (`Strip.longitudinalShift`) is a native strip of the same class
(`Strip.polygonClass_eq_of_translation`), and the sup-distance on the compact square is preserved
because the shift acts bijectively on the square. Hence the constants `ε₁, r` of the neighbourhood
forms (C2), obtained at one node, serve for every node. This gives the node-uniform forms for the
general datum (lower, upper), every ordinary stage (lower, upper) and the trine datum.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscClassSurgery

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeDiscFacePreglue
open JainFirst.Native.BlockG2 (lengthShift lengthShift_start lengthShift_finish
  lengthShift_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 512

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

section Translation

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}

/-- Translation covariance of the published compactified preglue in its node. -/
theorem compactifiedMap_lengthShift (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node node' : ℝ) {ε : ℝ} (hε : 0 < ε) (σ τ : CI) :
    compactifiedMap hω d node' hε (lengthShift (node' - node) σ, τ) =
      compactifiedMap hω d node hε (σ, τ) := by
  rcases chordInterval_trichotomy σ with hσ | hσ | ⟨s, hσ⟩
  · subst hσ
    rw [lengthShift_start, compactifiedMap_atOutput, compactifiedMap_atOutput]
  · subst hσ
    rw [lengthShift_finish, compactifiedMap_atInput, compactifiedMap_atInput]
  · subst hσ
    rw [lengthShift_stripParameter]
    have hp : ((s, (τ : ℝ)) : ℝ × ℝ) ∈ closedStrip := τ.property
    have hp' : ((s + (node' - node), (τ : ℝ)) : ℝ × ℝ) ∈ closedStrip := τ.property
    have hτ : chordParameter (τ : ℝ) = τ := Set.projIcc_val zero_le_one τ
    have h₁ := compactifiedMap_stripMap hω d node' hε hp'
    have h₂ := compactifiedMap_stripMap hω d node hε hp
    simp only [stripMap, hτ] at h₁ h₂
    rw [h₁, h₂]
    have hsc : sideCoordinate upper node' (s + (node' - node), (τ : ℝ)) =
        sideCoordinate upper node (s, (τ : ℝ)) := by
      have h : s + (node' - node) - node' = s - node := by ring
      cases upper
      · simp only [sideCoordinate, Bool.false_eq_true, ↓reduceIte, h]
      · simp only [sideCoordinate, ↓reduceIte, h]
    simp only [physicalMap, markedDiscMap, discCoordinate, hsc]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The genuine longitudinal translate of a native strip has the same class. -/
theorem polygonClass_longitudinalShift (g : Strip A x x) (c : ℝ) :
    (g.longitudinalShift c).polygonClass = g.polygonClass :=
  Strip.polygonClass_eq_of_translation (g.longitudinalShift c) g c (fun s t ↦ by
    rw [Strip.longitudinalShift_map, compactStripShift_finite])

/-- A native strip within `r` of the preglue at the node `node'` has a translate of the same class
within `r` of the preglue at the node `node`, at the same scale. -/
theorem dist_longitudinalShift_compactifiedMap_lt (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) (node node' : ℝ) {ε : ℝ} (hε : 0 < ε) {r : ℝ}
    (g : Strip A x x) (hg : ∀ p : Square, dist (g.map p) (compactifiedMap hω d node' hε p) < r)
    (p : Square) :
    dist ((g.longitudinalShift (node' - node)).map p) (compactifiedMap hω d node hε p) < r := by
  obtain ⟨σ, τ⟩ := p
  rw [Strip.longitudinalShift_map, compactStripShift_apply,
    ← compactifiedMap_lengthShift hω d node node' hε σ τ]
  exact hg _

end Translation

section General

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm IM M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁}

/-- **(C2), lower side, uniform in the node.** -/
theorem exists_lowerDisc_class_nhd_uniform [CompactSpace M]
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁)
    (hCompact₀ : IsCompact L₀) (hCompact₁ : IsCompact L₁)
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₀ = range j)
    (d : AttachedDisc x false)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime false))) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (node ε : ℝ) (hε : 0 < ε), ε < ε₁ → ∀ g : Strip A x x,
      (∀ p : ChordInterval × ChordInterval,
        dist (g.map p) (compactifiedMap hω.isNondegenerate d node hε p) < r) →
      g.polygonClass =
        (chordStationaryStrip A x).polygonClass + lowerNativeDiscLabelClass L₀ L₁ d.disc.relClass := by
  obtain ⟨ε₁, hε₁, r, hr, H⟩ :=
    exists_lowerDisc_class_nhd ret hCompact₀ hCompact₁ hω hj hL d hd 0
  refine ⟨ε₁, hε₁, r, hr, fun node ε hε hεlt g hg ↦ ?_⟩
  rw [← polygonClass_longitudinalShift g (node - 0)]
  exact H ε hε hεlt _ (dist_longitudinalShift_compactifiedMap_lt hω.isNondegenerate d 0 node hε g hg)

/-- **(C2), upper side, uniform in the node.** -/
theorem exists_upperDisc_class_nhd_uniform [CompactSpace M]
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁)
    (hCompact₀ : IsCompact L₀) (hCompact₁ : IsCompact L₁)
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₁ = range j)
    (d : AttachedDisc x true)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime true))) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (node ε : ℝ) (hε : 0 < ε), ε < ε₁ → ∀ g : Strip A x x,
      (∀ p : ChordInterval × ChordInterval,
        dist (g.map p) (compactifiedMap hω.isNondegenerate d node hε p) < r) →
      g.polygonClass =
        (chordStationaryStrip A x).polygonClass + upperNativeDiscLabelClass L₀ L₁ d.disc.relClass := by
  obtain ⟨ε₁, hε₁, r, hr, H⟩ :=
    exists_upperDisc_class_nhd ret hCompact₀ hCompact₁ hω hj hL d hd 0
  refine ⟨ε₁, hε₁, r, hr, fun node ε hε hεlt g hg ↦ ?_⟩
  rw [← polygonClass_longitudinalShift g (node - 0)]
  exact H ε hε hεlt _ (dist_longitudinalShift_compactifiedMap_lt hω.isNondegenerate d 0 node hε g hg)

end General

section Ordinary

open JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.DiscFaceIndex

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

local notation "𝔛" => TopCat.of (Dart E → UnitSphere)

/-- **(C3), lower side, neighbourhood form uniform in the node.** At every stage `s` (including `∅`)
there are `ε₁, r > 0` such that for EVERY node, every native strip within `r` of the ordinary lower
preglue at that node and a scale `ε < ε₁` has the class of the stationary strip plus the attached
vertex disc. -/
theorem exists_ordinaryLowerSmoothing_class_nhd_uniform (s : Finset E)
    (z : mixedStageChord G (P.data s) s) (a : LowerFaceFibre G φ z) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (node ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (P.data s) z z,
      (∀ p : ChordInterval × ChordInterval, dist (g.map p)
        (ordinaryPreglue (G := G) (φ := φ) (P := P) (s := s) (x := z) (upper := false)
          a node hε p) < r) →
      g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
        PolygonClass.disc (X := 𝔛) (stripLabels G.vertexConstraint (edgeStage s)) false a.1.val := by
  obtain ⟨ε₁, hε₁, r, hr, H⟩ := exists_ordinaryLowerSmoothing_class_nhd G φ P s z a 0
  refine ⟨ε₁, hε₁, r, hr, fun node ε hε hεlt g hg ↦ ?_⟩
  rw [← polygonClass_longitudinalShift g (node - 0)]
  exact H ε hε hεlt _
    (dist_longitudinalShift_compactifiedMap_lt (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      (fibreDisc (x := z) (upper := false) a) 0 node hε g hg)

/-- **(C3), upper side, neighbourhood form uniform in the node.** -/
theorem exists_ordinaryUpperSmoothing_class_nhd_uniform (s : Finset E)
    (z : mixedStageChord G (P.data s) s) (a : UpperFaceFibre G φ z) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (node ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (P.data s) z z,
      (∀ p : ChordInterval × ChordInterval, dist (g.map p)
        (ordinaryPreglue (G := G) (φ := φ) (P := P) (s := s) (x := z) (upper := true)
          a node hε p) < r) →
      g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
        PolygonClass.disc (X := 𝔛) (stripLabels G.vertexConstraint (edgeStage s)) true a.1.val := by
  obtain ⟨ε₁, hε₁, r, hr, H⟩ := exists_ordinaryUpperSmoothing_class_nhd G φ P s z a 0
  refine ⟨ε₁, hε₁, r, hr, fun node ε hε hεlt g hg ↦ ?_⟩
  rw [← polygonClass_longitudinalShift g (node - 0)]
  exact H ε hε hεlt _
    (dist_longitudinalShift_compactifiedMap_lt (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      (fibreDisc (x := z) (upper := true) a) 0 node hε g hg)

end Ordinary

section Trine

open JainFirst.Pairwise.TrineAmbient

variable {εL : ℝ} (F : TrineKleinHilbertHeightFamily εL) (a : JainFirst.Analysis.HilbertParameters)

/-- **(C4), neighbourhood form uniform in the node.** -/
theorem exists_trineSmoothing_class_nhd_uniform
    (x : HamiltonianChord (F.data a) globalTrine globalEquators) (upper : Bool)
    (b : TrineFaceFibre F a x upper) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (node ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (F.data a) x x,
      (∀ p : ChordInterval × ChordInterval, dist (g.map p) (trineFibrePreglue b node hε p) < r) →
      g.polygonClass = (chordStationaryStrip (F.data a) x).polygonClass +
        (trineNativeBoundaryClosedClass upper b.1.val).val := by
  obtain ⟨ε₁, hε₁, r, hr, H⟩ := exists_trineSmoothing_class_nhd F a x upper b 0
  refine ⟨ε₁, hε₁, r, hr, fun node ε hε hεlt g hg ↦ ?_⟩
  rw [← polygonClass_longitudinalShift g (node - 0)]
  exact H ε hε hεlt _
    (dist_longitudinalShift_compactifiedMap_lt isSymplectic_trineProductForm.isNondegenerate
      (fibreDisc b) 0 node hε g hg)

/-- **(C4), closed-class shape, neighbourhood form uniform in the node.** -/
theorem exists_trineSmoothing_closedClass_nhd_uniform
    (x : HamiltonianChord (F.data a) globalTrine globalEquators) (upper : Bool)
    (b : TrineFaceFibre F a x upper) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (node ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (F.data a) x x,
      (∀ p : ChordInterval × ChordInterval, dist (g.map p) (trineFibrePreglue b node hε p) < r) →
      g.polygonClass = (trineNativeBoundaryClosedClass upper b.1.val).val := by
  obtain ⟨ε₁, hε₁, r, hr, H⟩ := exists_trineSmoothing_closedClass_nhd F a x upper b 0
  refine ⟨ε₁, hε₁, r, hr, fun node ε hε hεlt g hg ↦ ?_⟩
  rw [← polygonClass_longitudinalShift g (node - 0)]
  exact H ε hε hεlt _
    (dist_longitudinalShift_compactifiedMap_lt isSymplectic_trineProductForm.isNondegenerate
      (fibreDisc b) 0 node hε g hg)

end Trine

end JainFirst.Unconditional.DiscClassSurgery
