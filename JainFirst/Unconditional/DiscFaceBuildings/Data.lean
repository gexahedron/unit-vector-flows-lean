module

public import JainFirst.Unconditional.DiscFaceBuildings.DiscStabilizer
public import JainFirst.Unconditional.DiscFaceBuildings.Normalize
public import JainFirst.Unconditional.Extraction.UnaryStability
public import JainFirst.Floer.UnaryFilledPolygonOfStrip
public import JainFirst.Floer.HamiltonianStationaryStripCore
public import JainFirst.NativeInterface.V2.NormalizedActualUnaryStripConversion
public import JainFirst.NativeInterface.V2.UnitBoundary
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.Floer.UnaryFilledPolygonOfStrip
import all JainFirst.Floer.UnaryStripPolygonSolution
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.HamiltonianStationaryStripCore

/-!
# The parametrized building of a minimal-disc face: data and validity

Blueprint action `ordinary-low-dimensional-compactification--disc-face-buildings`.

For a native geometry `D` whose unary marked data are the explicit strip data of its pairs
(`UnaryMarkedStripData D`) and whose labels are closed:

* `stationaryFill hData hL z d`: the actual stationary strip `Floer.chordStationaryStrip` at the chord
  `z`, filled on the unary domain `d` by `UnaryStrip.filledPolygonOfStrip` and transported to the
  native carrier `FilledPolygon (D.expand 1 ![a,b] d) …` along the marked-data equation (as in
  `unaryConfigurationOfStrip`). Its map reads `z` at the strip time (`stationaryFill_apply`), its energy
  is `0` and its normalized class is `0`.
* `discFaceData … z d q l δ`: the two-component building data — root the filled stationary strip
  `.main 1 ![a,b] (unaryInputs D a b z) z d (stationaryFill …)`, child the disc `.disc l δ`, the root's
  parent `0`, and the node `.node q 1`.
* `discFaceData_valid`: these data are a valid parametrized building when `q` lies on the side of
  strip time `0` (first label, `upper = false`) or `1` (second label, `upper = true`), the disc has the
  label of that side and the value of the chord end there at `1`, the frozen structure of the pair at
  that time is the structure of the label, and the disc is nonconstant.
-/

@[expose] public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscFaceBuildings

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-! ### The filled stationary strip on a unary domain -/

/-- The carrier data of a filled unary polygon, with labels: datum and expansion, side labels, ends. -/
abbrev LabelState (O : Type) (d : PolygonDomain 1) :=
  (Σ Q : PolygonData d form, PolygonExpansion Q) × ((Fin 2 → O) × (Fin 2 → C(ChordInterval, M)))

/-- The filled-polygon carrier of a labelled state. -/
abbrev LabelCarrier (L : O → Set M) {d : PolygonDomain 1} (s : LabelState (form := form) O d) :=
  FilledPolygon s.1.2 (L ∘ s.2.1) s.2.2

/-- Transport along an equality of labelled states keeps the map, the solution, its energy and the
normalized class. -/
theorem labelCarrier_cast {d : PolygonDomain 1} {s t : LabelState (form := form) O d} (h : s = t)
    (u : LabelCarrier L s) :
    (cast (congrArg (LabelCarrier L) h) u).solution.toFun = u.solution.toFun ∧
      (cast (congrArg (LabelCarrier L) h) u).solution.energy = u.solution.energy ∧
      (cast (congrArg (LabelCarrier L) h) u).normalizedPolygonClassWithLabels L t.2.1 =
        u.normalizedPolygonClassWithLabels L s.2.1 := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-- Transport along an equality of side sets keeps the solution and its energy. -/
theorem sideCarrier_cast {d : PolygonDomain 1} {Q : PolygonData d form} {P : PolygonExpansion Q}
    {A A' : Fin 2 → Set M} {ends : Fin 2 → C(ChordInterval, M)} (h : A = A')
    (u : FilledPolygon P A ends) :
    (cast (congrArg (fun B ↦ FilledPolygon P B ends) h) u).solution.toFun = u.solution.toFun ∧
      (cast (congrArg (fun B ↦ FilledPolygon P B ends) h) u).solution.energy =
        u.solution.energy := by
  subst h
  exact ⟨rfl, rfl⟩

omit [MetricSpace M] in
/-- The side sets of a unary strip are the labels `b, a`. -/
theorem unarySideSets_eq_labels (a b : O) : unarySideSets (L a) (L b) = L ∘ ![b, a] := by
  funext i
  fin_cases i <;> rfl

variable (D : NativeInterface.Geometry (form := form) L)

/-- The labelled state of the explicit strip data equals the native marked state. -/
theorem labelState_eq (hData : UnaryMarkedStripData D) {a b : O} (z : D.Generators a b)
    (d : PolygonDomain 1) :
    ((⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩,
      (![b, a], unaryEndPaths z z)) : LabelState (form := form) O d) =
    (unaryMarkedData D ![a, b] d,
      (FloerGeometry.sideLabels ![a, b], D.endPaths ![a, b] (unaryInputs D a b z) z)) :=
  Prod.ext (hData a b d).symm
    (Prod.ext (unary_sideLabels_eq a b).symm (unary_endPaths_eq D a b z z).symm)

/-- The filled stationary strip before the transport to the native carrier, with label sides. -/
def stationaryFillLabelled (hL : ∀ a, IsClosed (L a)) {a b : O} (z : D.Generators a b)
    (d : PolygonDomain 1) :
    FilledPolygon (explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d))
      (L ∘ ![b, a]) (unaryEndPaths z z) :=
  cast (congrArg (fun B ↦ FilledPolygon
      (explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)) B (unaryEndPaths z z))
    (unarySideSets_eq_labels a b))
    (filledPolygonOfStrip d (chordStationaryStrip (D.pairData a b) z) (hL a) (hL b))

/-- The carrier of the explicit strip data is the native carrier. -/
theorem stationaryCarrier_eq (hData : UnaryMarkedStripData D) {a b : O} (z : D.Generators a b)
    (d : PolygonDomain 1) :
    FilledPolygon (explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d))
        (L ∘ ![b, a]) (unaryEndPaths z z) =
      FilledPolygon (D.expand 1 ![a, b] d) (L ∘ FloerGeometry.sideLabels ![a, b])
        (D.endPaths ![a, b] (unaryInputs D a b z) z) :=
  congrArg (LabelCarrier L) (labelState_eq D hData z d)

/-- **The stationary strip at the chord `z`, filled on the unary domain `d`**, as an actual filled
polygon of the native geometry, with the native ends `z, z`. -/
def stationaryFill (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a)) {a b : O}
    (z : D.Generators a b) (d : PolygonDomain 1) :
    FilledPolygon (D.expand 1 ![a, b] d) (L ∘ FloerGeometry.sideLabels ![a, b])
      (D.endPaths ![a, b] (unaryInputs D a b z) z) :=
  cast (stationaryCarrier_eq D hData z d) (stationaryFillLabelled D hL z d)

/-- The transport to the native carrier keeps the solution, its energy and the normalized class. -/
theorem stationaryFill_readback (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (z : D.Generators a b) (d : PolygonDomain 1) :
    (stationaryFill D hData hL z d).solution.toFun =
        (stationaryFillLabelled D hL z d).solution.toFun ∧
      (stationaryFill D hData hL z d).solution.energy =
        (stationaryFillLabelled D hL z d).solution.energy ∧
      (stationaryFill D hData hL z d).normalizedPolygonClassWithLabels L
          (FloerGeometry.sideLabels ![a, b]) =
        (stationaryFillLabelled D hL z d).normalizedPolygonClassWithLabels L ![b, a] :=
  labelCarrier_cast (labelState_eq D hData z d) (stationaryFillLabelled D hL z d)

/-- The filled stationary strip reads the stationary strip in the strip coordinates of `d`. -/
theorem stationaryFill_toFun (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (z : D.Generators a b) (d : PolygonDomain 1) :
    (stationaryFill D hData hL z d).solution.toFun =
      unaryPolygonMap d (chordStationaryStrip (D.pairData a b) z) := by
  rw [(stationaryFill_readback D hData hL z d).1, stationaryFillLabelled,
    (sideCarrier_cast (unarySideSets_eq_labels a b) _).1]
  rfl

/-- The filled stationary strip takes the value of the chord at the strip time. -/
theorem stationaryFill_apply (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (z : D.Generators a b) (d : PolygonDomain 1) (w : ℂ) :
    (stationaryFill D hData hL z d).solution.toFun w = z.val (chordParameter (unaryTime d w)) := by
  rw [stationaryFill_toFun]
  rfl

/-- The filled stationary strip has energy `0`. -/
theorem stationaryFill_energy (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (z : D.Generators a b) (d : PolygonDomain 1) :
    (stationaryFill D hData hL z d).solution.energy = 0 := by
  rw [(stationaryFill_readback D hData hL z d).2.1,
    stationaryFillLabelled, (sideCarrier_cast (unarySideSets_eq_labels a b) _).2]
  change (polygonOfStrip d (chordStationaryStrip (D.pairData a b) z)).energy = 0
  rw [polygonOfStrip_energy, chordStationaryStrip_energy]

/-- The filled stationary strip has normalized class `0`. -/
theorem stationaryFill_class (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (z : D.Generators a b) (d : PolygonDomain 1) :
    (stationaryFill D hData hL z d).normalizedPolygonClassWithLabels L
      (FloerGeometry.sideLabels ![a, b]) = 0 := by
  rw [(stationaryFill_readback D hData hL z d).2.2]
  apply normalizedActualUnaryClass_eq_zero_of_zeroEnergy D a b (input := z) (output := z) d
  rw [stationaryFillLabelled, (sideCarrier_cast (unarySideSets_eq_labels a b) _).2]
  change (polygonOfStrip d (chordStationaryStrip (D.pairData a b) z)).energy = 0
  rw [polygonOfStrip_energy, chordStationaryStrip_energy]

/-! ### The two-component building data -/

variable (J : O → SmoothAlmostComplexStructure I M)

/-- The filled stationary strip as a root component. -/
def stationaryRoot (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a)) {a b : O}
    (z : D.Generators a b) (d : PolygonDomain 1) : BuildingComponent D J :=
  .main 1 ![a, b] (unaryInputs D a b z) z d (stationaryFill D hData hL z d)

/-- **The parametrized building data of a minimal-disc face**: the stationary strip at `z` filled on
`d` (root), the disc `δ` (child), one node with flags `q` on the root and `1` on the disc. -/
def discFaceData (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a)) {a b : O}
    (z : D.Generators a b) (d : PolygonDomain 1) (q : ℂ) (l : O)
    (δ : HolomorphicDisc I (L l) (J l)) : FullBuildingData D J where
  edges := 1
  component := ![stationaryRoot D J hData hL z d, .disc l δ]
  parent := fun _ ↦ 0
  link := fun _ ↦ .node (q : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)

theorem discFaceData_component_zero (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (z : D.Generators a b) (d : PolygonDomain 1) (q : ℂ) (l : O)
    (δ : HolomorphicDisc I (L l) (J l)) :
    (discFaceData D J hData hL z d q l δ).component 0 =
      .main 1 ![a, b] (unaryInputs D a b z) z d (stationaryFill D hData hL z d) := rfl

theorem discFaceData_component_one (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (z : D.Generators a b) (d : PolygonDomain 1) (q : ℂ) (l : O)
    (δ : HolomorphicDisc I (L l) (J l)) :
    (discFaceData D J hData hL z d q l δ).component 1 = .disc l δ := rfl

/-- The node flags at the two vertices: `q` at the root, `1` at the disc. -/
theorem graphFlags_discFaceData (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (z : D.Generators a b) (d : PolygonDomain 1) (q : ℂ) (l : O)
    (δ : HolomorphicDisc I (L l) (J l)) (endPoint : Fin 2 → ℕ → Option (OnePoint ℂ))
    (v : Fin 2) :
    graphFlags (discFaceData D J hData hL z d q l δ).parent Fin.succ
        (discFaceData D J hData hL z d q l δ).link endPoint v =
      ![[(q : OnePoint ℂ)], [((1 : ℂ) : OnePoint ℂ)]] v := by
  fin_cases v <;> simp [graphFlags, discFaceData]

/-- The boundary side index of a disc on the first (`upper = false`, strip time `0`) or second
(`upper = true`, strip time `1`) label of a unary domain. -/
def sideIndex (upper : Bool) : Fin 2 := cond upper 0 1

/-- The strip time of that side. -/
def sideTime (upper : Bool) : ℝ := cond upper 1 0

/-- The chord end at that side. -/
def sideEnd (upper : Bool) : ChordInterval := cond upper chordFinish chordStart

/-- The label of that side. -/
def sideLabel (a b : O) (upper : Bool) : O := cond upper b a

theorem unaryTime_of_mem_sideIndex {d : PolygonDomain 1} {upper : Bool} {q : ℂ}
    (hq : q ∈ d.side (sideIndex upper)) : unaryTime d q = sideTime upper := by
  cases upper
  · exact unaryTime_onSide_one d hq
  · exact unaryTime_onSide_zero d hq

theorem chordParameter_sideTime (upper : Bool) : chordParameter (sideTime upper) = sideEnd upper := by
  cases upper
  · exact projIcc_left zero_le_one
  · exact projIcc_right zero_le_one

theorem sideLabels_sideIndex (a b : O) (upper : Bool) :
    FloerGeometry.sideLabels ![a, b] (sideIndex upper) = sideLabel a b upper := by
  cases upper <;> rfl

theorem side_subset_discBoundary (d : PolygonDomain 1) (i : Fin 2) : d.side i ⊆ discBoundary := by
  rintro z ⟨t, -, rfl⟩
  rw [mem_sphere_zero_iff_norm, Complex.norm_exp, Complex.mul_re]
  simp

/-- The root of the face data takes at the node flag the value of the chord end of the side. -/
theorem stationaryRoot_map_flag (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (z : D.Generators a b) (d : PolygonDomain 1) {upper : Bool} {q : ℂ}
    (hq : q ∈ d.side (sideIndex upper)) :
    (stationaryRoot D J hData hL z d).map D J (q : OnePoint ℂ) = z.val (sideEnd upper) := by
  change (stationaryFill D hData hL z d).solution.toFun q = _
  rw [stationaryFill_apply, unaryTime_of_mem_sideIndex hq, chordParameter_sideTime]

/-- **Validity of the face data.** The data of `discFaceData` form a valid parametrized building when
the node flag `q` lies on the side `sideIndex upper` of `d`, the disc lies on the label of that side
and takes at `1` the value of the chord end there, the frozen structure of the pair datum at the strip
time of that side is the structure of the label, and the disc is nonconstant. -/
theorem discFaceData_valid (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a)) {a b : O}
    (z : D.Generators a b) (d : PolygonDomain 1) {upper : Bool} {q : ℂ}
    (hq : q ∈ d.side (sideIndex upper)) {l : O} (hl : l = sideLabel a b upper)
    (δ : HolomorphicDisc I (L l) (J l)) (hδ1 : δ.val 1 = z.val (sideEnd upper))
    (hJ : ∀ y : M, (D.pairData a b).complexStructure.tangentEndomorphism (sideTime upper, y) =
      (J l).toEndomorphism y)
    (hδ : δ.val.Nonconstant) :
    (discFaceData D J hData hL z d q l δ).Valid D J := by
  classical
  have hqs : q ∈ d.surface := d.side_subset_surface _ hq
  have hqb : q ∈ discBoundary := side_subset_discBoundary d _ hq
  have h1b : (1 : ℂ) ∈ discBoundary := by simp
  have hflags := graphFlags_discFaceData D J hData hL z d q l δ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    fin_cases e
    simp [discFaceData]
  · intro e
    fin_cases e
    change ((q : OnePoint ℂ) ∈ (stationaryRoot D J hData hL z d).source D J ∧
        ((1 : ℂ) : OnePoint ℂ) ∈ (BuildingComponent.disc l δ : BuildingComponent D J).source D J ∧
        (stationaryRoot D J hData hL z d).map D J (q : OnePoint ℂ) =
          (BuildingComponent.disc l δ : BuildingComponent D J).map D J ((1 : ℂ) : OnePoint ℂ) ∧
        ((q : OnePoint ℂ) ∈ (stationaryRoot D J hData hL z d).boundary D J ↔
          ((1 : ℂ) : OnePoint ℂ) ∈
            (BuildingComponent.disc l δ : BuildingComponent D J).boundary D J) ∧
        ((q : OnePoint ℂ) ∈ (stationaryRoot D J hData hL z d).boundary D J → ∃ a',
          (q : OnePoint ℂ) ∈ (stationaryRoot D J hData hL z d).side D J a' ∧
          ((1 : ℂ) : OnePoint ℂ) ∈
            (BuildingComponent.disc l δ : BuildingComponent D J).side D J a') ∧
        (∀ y, (stationaryRoot D J hData hL z d).structure D J (q : OnePoint ℂ) y =
          (BuildingComponent.disc l δ : BuildingComponent D J).structure D J
            ((1 : ℂ) : OnePoint ℂ) y))
    refine ⟨⟨q, hqs, rfl⟩, ⟨1, by simp, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [stationaryRoot_map_flag D J hData hL z d hq]
      exact hδ1.symm
    · exact ⟨fun _ ↦ ⟨1, h1b, rfl⟩, fun _ ↦ ⟨q, ⟨hqs, hqb⟩, rfl⟩⟩
    · intro _
      refine ⟨l, ⟨q, ⟨sideIndex upper, ?_, hq⟩, rfl⟩, ?_⟩
      · rw [sideLabels_sideIndex, hl]
      · change ((1 : ℂ) : OnePoint ℂ) ∈ (if l = l then
          (fun z : ℂ ↦ (z : OnePoint ℂ)) '' discBoundary else ∅)
        rw [ite_eq_left rfl]
        exact ⟨1, h1b, rfl⟩
    · intro y
      change ((D.polygonData 1 ![a, b] d).complexStructure q).toEndomorphism y =
        (J l).toEndomorphism y
      rw [unaryStripData_of_marked hData a b d, UnaryStrip.polygonData_endomorphism,
        unaryTime_of_mem_sideIndex hq]
      exact hJ y
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [hflags _ 0]
      simp
    · rw [hflags _ 1]
      simp
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [hflags _ 0]
      exact finite_main_automorphisms_of_mark D J ![a, b] (unaryInputs D a b z) z d
        (stationaryFill D hData hL z d) _ hqs (by simp)
    · rw [hflags _ 1]
      exact finite_disc_automorphisms_of_mark_one D J δ hδ _ (by simp)
  · refine Fin.forall_fin_two.2 ⟨fun _ ↦ ?_, fun hconst ↦ ?_⟩
    · rw [hflags _ 0]
      change 3 ≤ (List.ofFn (D.endPaths ![a, b] (unaryInputs D a b z) z)).length +
        specialPointCount ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' (d.surface ∩ discBoundary))
          (![[(q : OnePoint ℂ)], [((1 : ℂ) : OnePoint ℂ)]] 0)
      have hqn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hqb
      simp [specialPointCount, hqs, hqn]
    · exfalso
      obtain ⟨x, hx⟩ := hconst
      obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩, hne⟩ := hδ
      have h₁ := hx ((z₁ : ℂ) : OnePoint ℂ) ⟨z₁, hz₁, rfl⟩
      have h₂ := hx ((z₂ : ℂ) : OnePoint ℂ) ⟨z₂, hz₂, rfl⟩
      exact hne (h₁.trans h₂.symm)

end JainFirst.Unconditional.DiscFaceBuildings
