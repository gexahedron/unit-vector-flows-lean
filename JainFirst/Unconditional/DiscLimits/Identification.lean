module

public import JainFirst.Unconditional.DiscLimits.RootedLimits
public import JainFirst.DiscBoundaryExpansionEmbedding
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.Floer.GeometricCounts
import all JainFirst.LagrangianBoundaryEnergy
import all JainFirst.Floer.UnaryStripPerturbations

/-!
# Identification of a two-component minimal-disc building with its face building

A COMPONENT of the blueprint action `face-list--disc-limits` ("Identify the bubbled boundary limits with
minimal-disc faces"); it is NOT the action. The action classifies an arbitrary `FullConverges` limit of
index-two strips; this module proves only the last step of that classification, which the statement
referee of `ordinary-low-dimensional-compactification--disc-face-buildings` assigned to it: once a
limiting building is known to have the two-component shape below, it IS the face building of
`DiscFaceBuildings`. The exclusion of every other bubbled configuration (spheres, several discs, a disc on
a nonstationary root, higher Maslov, other strip levels) is not proved here; a disc or sphere root is
excluded for every limit by `root_ends_ne_nil_of_parametrizedConverges` (module `RootedLimits`).

The shape: a valid two-component node building whose root is a unary main component
`.main 1 X x z d U` on the face's labels, with ANY filled polygon `U` whose map on the punctured disc of
`d` is the stationary strip at the output chord `z` (`U(y) = z(t_d(y))`), and whose child is the disc
`.disc l u.map` of a marked representative `u` of the face's Maslov-two fibre element, attached by the node
flags `(q, m)` with `q` on the boundary arc of `d` on the side of the face and `m = markPoint u` the ACTUAL
mark of `u`.

* `energy_eq_zero_of_stationaryMap`, `class_eq_zero_of_stationaryMap`: such a root has energy `0` and
  normalized class `0` (the energy integrand only sees the map near interior points; a zero-energy actual
  unary main has class `0`, `normalizedActualUnaryClass_eq_zero_of_zeroEnergy`).
* `reparametrizes_faceParametrized`: ONE generating step `BuildingReparametrizes` to the published face
  data `faceParametrized hI f d hq (NormalizedRep.ofRep _ u hu)`: the identity strip translation on the
  root and, on the disc, the rotation `w ↦ m⁻¹ w` normalizing the mark `m` to `1`
  (`normalizeMarked`, `DiscFaceBuildings.Normalize`).
* `mk_nodeData_eq_faceBuildingAt`: for canonical labels `![a, b]` and inputs `unaryInputs D a b z`;
  `mk_nodeData_eq_discFaceBuilding`: for an arbitrary label path `X`, inputs `x` and output `z` of a face
  `f : StationaryBubbles D J μ 1 X x z` (the repack: `X = ![X 0, X 1]` and `x = unaryInputs … z`, the
  latter from the face's own `x 0 = z`).
* `stage_mk_eq_stageDiscFaceBuilding` (every stage), `base_mk_eq_stageDiscFaceBuilding` (the base stage
  `P(∅)`) and `trine_mk_eq_trineDiscFaceBuilding` (the local datum `S`), both sides (`f` on the first or
  the second label).
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscLimits

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.DiscFaceBuildings

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Generic

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

/-! ### A unary root with the stationary map has energy and class zero -/

/-- A filled unary polygon of the native geometry whose map on the punctured disc of `d` is the
stationary strip at `w` (`U(y) = w(t_d(y))`) has energy `0`. -/
theorem energy_eq_zero_of_stationaryMap (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (w : D.Generators a b) (d : PolygonDomain 1)
    (U : FilledPolygon (D.expand 1 ![a, b] d) (L ∘ FloerGeometry.sideLabels ![a, b])
      (D.endPaths ![a, b] (unaryInputs D a b w) w))
    (hU : ∀ y ∈ d.surface, U.solution.toFun y = w.val (chordParameter (unaryTime d y))) :
    U.solution.energy = 0 := by
  have hEq : EqOn U.solution.toFun (stationaryFill D hData hL w d).solution.toFun d.surface :=
    fun y hy ↦ by rw [hU y hy, stationaryFill_apply]
  rw [← stationaryFill_energy D hData hL w d]
  unfold Polygon.energy
  refine MeasureTheory.setIntegral_congr_fun measurableSet_ball (fun z hz ↦ ?_)
  have hev : U.solution.toFun =ᶠ[𝓝 z] (stationaryFill D hData hL w d).solution.toFun :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
      (fun y hy ↦ hEq (DiscBoundaryExpansion.openDisc_subset_surface d hy))
  unfold PolygonData.energyDensity PolygonData.derivative
  rw [hev.mfderiv_eq, hev.eq_of_nhds]
  rfl

/-- Such a root has normalized class `0`. -/
theorem class_eq_zero_of_stationaryMap (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (w : D.Generators a b) (d : PolygonDomain 1)
    (U : FilledPolygon (D.expand 1 ![a, b] d) (L ∘ FloerGeometry.sideLabels ![a, b])
      (D.endPaths ![a, b] (unaryInputs D a b w) w))
    (hU : ∀ y ∈ d.surface, U.solution.toFun y = w.val (chordParameter (unaryTime d y))) :
    U.normalizedPolygonClassWithLabels L (FloerGeometry.sideLabels ![a, b]) = 0 := by
  obtain ⟨-, he, hc⟩ := labelCarrier_cast (labelState_eq D hData w d).symm U
  refine Eq.trans hc.symm ?_
  exact normalizedActualUnaryClass_eq_zero_of_zeroEnergy D a b (input := w) (output := w) d _
    (he.trans (energy_eq_zero_of_stationaryMap hData hL w d U hU))

/-! ### One generating step to the published face data -/

/-- The rotation `w ↦ m⁻¹ w` sending the actual mark `m` of a marked disc to `1`. -/
def markRotation {l : O} {B : DiscClass (L l)} (u : MarkedDisc (J l) 1 B) : DiscAutomorphism :=
  discRotation (markPoint u)⁻¹ (by rw [norm_inv, norm_markPoint, inv_one])

theorem markPoint_ne_zero {l : O} {B : DiscClass (L l)} (u : MarkedDisc (J l) 1 B) :
    markPoint u ≠ 0 :=
  norm_pos_iff.1 ((norm_markPoint u) ▸ one_pos)

/-- The rotation sends the actual mark to `1`. -/
theorem markRotation_mark {l : O} {B : DiscClass (L l)} (u : MarkedDisc (J l) 1 B) :
    (markRotation u).toFun (markPoint u) = 1 := by
  rw [markRotation, discRotation_apply, inv_mul_cancel₀ (markPoint_ne_zero u)]

/-- The marked map is the normalized map after the rotation. -/
theorem eqOn_normalizeMarked_markRotation {l : O} {B : DiscClass (L l)} (u : MarkedDisc (J l) 1 B) :
    EqOn u.map.val ((normalizeMarked u).map.val ∘ (markRotation u).toFun) closedDisc := by
  intro y _
  change u.map.val y = u.map.val (markPoint u * ((markPoint u)⁻¹ * y))
  rw [← mul_assoc, mul_inv_cancel₀ (markPoint_ne_zero u), one_mul]

/-- **One generating step.** The two-component node building with root `.main 1 ![a, b] (unaryInputs D a
b w) w d U` (`U` with the stationary map at `w`) and child the disc of a marked representative `u` of the
fibre element of `f`, with flags `q` (on the side of `f`) and the actual mark of `u`, is related by ONE
`BuildingReparametrizes` step to the published face data with the normalized representative of `u`: the
strip translation by `0` on the root, the rotation `w ↦ m⁻¹ w` on the disc. -/
theorem reparametrizes_faceParametrized (hI : DiscFaceInputs D J μ) {a b : O}
    {input w : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input w)
    (d : PolygonDomain 1)
    (U : FilledPolygon (D.expand 1 ![a, b] d) (L ∘ FloerGeometry.sideLabels ![a, b])
      (D.endPaths ![a, b] (unaryInputs D a b w) w))
    (hU : ∀ y ∈ d.surface, U.solution.toFun y = w.val (chordParameter (unaryTime d y)))
    {q : ℂ} (hq : q ∈ d.side (faceSideIndex f))
    (u : MarkedDisc (J (faceFibre f).1) 1 (faceFibre f).2.2.1.val)
    (hu : (Quotient.mk _ u : DiscModuli (J (faceFibre f).1) 1 (faceFibre f).2.2.1.val) =
      (faceFibre f).2.2.2.val)
    (h : (nodeData D J (.main 1 ![a, b] (unaryInputs D a b w) w d U)
      (.disc (faceFibre f).1 u.map) (q : OnePoint ℂ) ((markPoint u : ℂ) : OnePoint ℂ)).Valid D J) :
    BuildingReparametrizes D J ⟨_, h⟩
      (faceParametrized hI f d hq (NormalizedRep.ofRep (faceFibre f).2.2 u hu)) := by
  classical
  have hqs : q ∈ d.surface := d.side_subset_surface _ hq
  set c : ℝ := (unaryStripCoordinate d q).1 - (unaryStripCoordinate d q).1 with hc
  set φ : DiscAutomorphism := markRotation u with hφdef
  have hφ := eqOn_normalizeMarked_markRotation u
  have hP := unaryStripData_of_marked hI.markedStripData a b
  have hm : markPoint u ∈ closedDisc :=
    sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (norm_markPoint u))
  refine ⟨Equiv.refl _, ![levelGauge d d c, discGauge φ], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Sources.
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact levelGauge_image_surface d d c
    · exact discGauge_image_closedDisc φ
  · -- Maps.
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      change U.solution.toFun x =
        (stationaryRoot D J hI.markedStripData hI.closed w d).map D J (levelGauge d d c (x : OnePoint ℂ))
      rw [← coe_affineRead_levelGauge d d c hx]
      change U.solution.toFun x = (stationaryFill D hI.markedStripData hI.closed w d).solution.toFun
        (affineRead (levelGauge d d c) x)
      rw [stationaryFill_apply, unaryTime_affineRead_levelGauge d d c hx]
      exact hU x hx
    · rintro _ ⟨x, hx, rfl⟩
      change u.map.val x = (BuildingComponent.disc (faceFibre f).1
        (NormalizedRep.ofRep (faceFibre f).2.2 u hu).val.map : BuildingComponent D J).map D J
          (discGauge φ (x : OnePoint ℂ))
      rw [discGauge_coe φ hx]
      exact hφ hx
  · -- Sides.
    refine Fin.forall_fin_two.2 ⟨fun a' ↦ ?_, fun a' ↦ ?_⟩
    · exact levelGauge_image_sides d d c _ a'
    · change discGauge φ '' (if a' = (faceFibre f).1 then
          (fun z : ℂ ↦ (z : OnePoint ℂ)) '' discBoundary else ∅) =
        (if a' = (faceFibre f).1 then (fun z : ℂ ↦ (z : OnePoint ℂ)) '' discBoundary else ∅)
      split_ifs
      · exact discGauge_image_discBoundary φ
      · exact image_empty _
  · -- Ends.
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · -- End points.
    refine Fin.forall_fin_two.2 ⟨fun i p hp ↦ ?_, fun i p hp ↦ ?_⟩
    · change (if h : i < 1 + 1 then some (d.puncture ⟨i, h⟩ : OnePoint ℂ) else none) = some p at hp
      split_ifs at hp with hi
      · obtain rfl := Option.some_injective _ hp
        refine ⟨(d.puncture ⟨i, hi⟩ : OnePoint ℂ), ?_, levelGauge_puncture d d c ⟨i, hi⟩⟩
        change (if h : i < 1 + 1 then some (d.puncture ⟨i, h⟩ : OnePoint ℂ) else none) = _
        simp only [hi, ↓reduceDIte]
    · exact absurd hp (by simp [BuildingComponent.endPoint, nodeData, twoLinked])
  · -- Perturbation data.
    refine Fin.forall_fin_two.2 ⟨fun x hx w' y ↦ ?_, fun x hx w' y ↦ ⟨rfl, rfl⟩⟩
    have hxs : x ∈ d.surface := by
      obtain ⟨x', hx', he⟩ := hx
      rwa [← OnePoint.coe_injective he]
    have hinv := EquationData.levelGaugeInvariant (D.pairData a b) d d c x hxs w' y
    change NativeInterface.oneForm (D.polygonData 1 ![a, b] d) x w' y =
        NativeInterface.oneForm (D.polygonData 1 ![a, b] d) (affineRead (levelGauge d d c) x)
          (fderiv ℝ (affineRead (levelGauge d d c)) x w') y ∧
      ((D.polygonData 1 ![a, b] d).complexStructure x).toEndomorphism y =
        ((D.polygonData 1 ![a, b] d).complexStructure
          (affineRead (levelGauge d d c) x)).toEndomorphism y
    rw [hP d]
    exact ⟨hinv.1.symm, hinv.2.symm⟩
  · -- Links.
    intro i
    obtain ⟨iv, hiv⟩ := i
    obtain rfl : iv = 0 := by
      change iv < 1 at hiv
      omega
    refine ⟨⟨0, hiv⟩, rfl, rfl, ?_⟩
    change levelGauge d d c (q : OnePoint ℂ) = (q : OnePoint ℂ) ∧
      discGauge φ ((markPoint u : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)
    refine ⟨levelGauge_flag hqs hqs rfl, ?_⟩
    rw [discGauge_coe φ hm, hφdef, markRotation_mark]
  · refine ⟨?_, ?_⟩
    · -- Energy.
      change ∑ v : Fin 2, (![BuildingComponent.main 1 ![a, b] (unaryInputs D a b w) w d U,
          BuildingComponent.disc (faceFibre f).1 u.map] v).energy D J =
        ∑ v : Fin 2, ((faceData hI f d q (NormalizedRep.ofRep (faceFibre f).2.2 u hu)).component
          v).energy D J
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      change U.solution.energy + u.map.val.area form =
        (stationaryFill D hI.markedStripData hI.closed w d).solution.energy +
          (normalizeMarked u).map.val.area form
      rw [stationaryFill_energy, energy_eq_zero_of_stationaryMap hI.markedStripData hI.closed w d U hU,
        disc_area_eq_of_reparam form φ hφ]
    · -- Class.
      change ∑ v : Fin 2, (![BuildingComponent.main 1 ![a, b] (unaryInputs D a b w) w d U,
          BuildingComponent.disc (faceFibre f).1 u.map] v).class D J =
        ∑ v : Fin 2, ((faceData hI f d q (NormalizedRep.ofRep (faceFibre f).2.2 u hu)).component
          v).class D J
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      change U.normalizedPolygonClassWithLabels L (FloerGeometry.sideLabels ![a, b]) +
          JainFirst.PolygonClass.disc (X := TopCat.of M) L (faceFibre f).1 u.map.val.relClass =
        (stationaryFill D hI.markedStripData hI.closed w d).normalizedPolygonClassWithLabels L
            (FloerGeometry.sideLabels ![a, b]) +
          JainFirst.PolygonClass.disc (X := TopCat.of M) L (faceFibre f).1
            (normalizeMarked u).map.val.relClass
      rw [stationaryFill_class, class_eq_zero_of_stationaryMap hI.markedStripData hI.closed w d U hU,
        u.class_eq, (normalizeMarked u).class_eq]

/-! ### The identification -/

/-- **Identification, canonical labels** (a COMPONENT of `face-list--disc-limits`). Every valid
two-component node building whose root is a unary main component `.main 1 ![a, b] (unaryInputs D a b w)
w d U` with the stationary map at `w` and whose child is the disc of a marked representative `u` of the
fibre element of the face `f`, attached by the flags `q` (on the arc of `d` on the side of `f`) and the
actual mark of `u`, IS the face building `faceBuildingAt hI f` of `DiscFaceBuildings`. -/
theorem mk_nodeData_eq_faceBuildingAt (hI : DiscFaceInputs D J μ) {a b : O}
    {input w : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input w)
    (d : PolygonDomain 1)
    (U : FilledPolygon (D.expand 1 ![a, b] d) (L ∘ FloerGeometry.sideLabels ![a, b])
      (D.endPaths ![a, b] (unaryInputs D a b w) w))
    (hU : ∀ y ∈ d.surface, U.solution.toFun y = w.val (chordParameter (unaryTime d y)))
    {q : ℂ} (hq : q ∈ d.side (faceSideIndex f))
    (u : MarkedDisc (J (faceFibre f).1) 1 (faceFibre f).2.2.1.val)
    (hu : (Quotient.mk _ u : DiscModuli (J (faceFibre f).1) 1 (faceFibre f).2.2.1.val) =
      (faceFibre f).2.2.2.val)
    (h : (nodeData D J (.main 1 ![a, b] (unaryInputs D a b w) w d U)
      (.disc (faceFibre f).1 u.map) (q : OnePoint ℂ) ((markPoint u : ℂ) : OnePoint ℂ)).Valid D J) :
    (Quotient.mk (buildingSetoid D J) ⟨_, h⟩ : FullBuilding D J) = faceBuildingAt hI f :=
  (Quotient.sound (Relation.EqvGen.rel _ _
    (reparametrizes_faceParametrized hI f d U hU hq u hu h))).trans
    (faceData_mk hI f d hq (NormalizedRep.ofRep (faceFibre f).2.2 u hu))

set_option maxHeartbeats 1000000 in
/-- **Identification, arbitrary label path** (a COMPONENT of `face-list--disc-limits`). For a face
`f : StationaryBubbles D J μ 1 X x z` and a valid two-component node building with root
`.main 1 X x z d U` (`U` with the stationary map at `z`) and child the disc of a marked representative
`u` of the fibre element of `f`, attached by the flags `q` (on the arc of `d` on the side of `f`) and the
actual mark of `u`: the building is `discFaceBuilding μ hI 1 X x z f`. The repack to canonical labels
and inputs uses `X = ![X 0, X 1]` and, from the face itself, `x 0 = z`. -/
theorem mk_nodeData_eq_discFaceBuilding (hI : DiscFaceInputs D J μ) (X : Fin 2 → O)
    (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last 1))) (f : Floer.V2.StationaryBubbles D J μ 1 X x z)
    (d : PolygonDomain 1)
    (U : FilledPolygon (D.expand 1 X d) (L ∘ FloerGeometry.sideLabels X) (D.endPaths X x z))
    (hU : ∀ y ∈ d.surface, U.solution.toFun y = z.val (chordParameter (unaryTime d y)))
    {q : ℂ} (hq : q ∈ d.side (faceSideIndex (bubblesAt f)))
    (u : MarkedDisc (J (faceFibre (bubblesAt f)).1) 1 (faceFibre (bubblesAt f)).2.2.1.val)
    (hu : (Quotient.mk _ u : DiscModuli (J (faceFibre (bubblesAt f)).1) 1
      (faceFibre (bubblesAt f)).2.2.1.val) = (faceFibre (bubblesAt f)).2.2.2.val)
    (h : (nodeData D J (.main 1 X x z d U) (.disc (faceFibre (bubblesAt f)).1 u.map)
      (q : OnePoint ℂ) ((markPoint u : ℂ) : OnePoint ℂ)).Valid D J) :
    (Quotient.mk (buildingSetoid D J) ⟨_, h⟩ : FullBuilding D J) = discFaceBuilding μ hI 1 X x z f := by
  obtain ⟨X₀, X₁, rfl⟩ : ∃ X₀ X₁ : O, X = ![X₀, X₁] :=
    ⟨X 0, X 1, funext fun i ↦ by fin_cases i <;> rfl⟩
  have hx : x = unaryInputs D X₀ X₁ z := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact (bubblesAt f).property
  subst hx
  exact mk_nodeData_eq_faceBuildingAt (a := ![X₀, X₁] 0) (b := ![X₀, X₁] 1) hI (bubblesAt f) d U hU
    hq u hu h

end Generic

/-! ### The retained geometries -/

section Stage

open JainFirst.Unconditional.NativeRetainedUnaryGeometry

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : _root_.JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStage.OrdinaryStageFamily G φ axes F aL) (s : Finset E)

/-- **Every ordinary stage `P(s)`** (a COMPONENT of `face-list--disc-limits`): the two-component node
building with a unary root on the face's labels carrying the stationary map at `z` and the disc of a
marked representative of the face's fibre element at its actual mark is the stage face building
`stageDiscFaceBuilding G φ P s 1 X x z f`, for a face on either label. -/
theorem stage_mk_eq_stageDiscFaceBuilding (X : Fin 2 → Option (Finset E))
    (x : ∀ i : Fin 1, (Stage.geometry G φ P s).Generators (X i.castSucc) (X i.succ))
    (z : (Stage.geometry G φ P s).Generators (X 0) (X (Fin.last 1)))
    (f : Floer.V2.StationaryBubbles (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) 1 X x z) (d : PolygonDomain 1)
    (U : FilledPolygon ((Stage.geometry G φ P s).expand 1 X d)
      (_root_.JainFirst.Pairwise.mixedStageLabels G ∘ FloerGeometry.sideLabels X) ((Stage.geometry G φ P s).endPaths X x z))
    (hU : ∀ y ∈ d.surface, U.solution.toFun y = z.val (chordParameter (unaryTime d y)))
    {q : ℂ} (hq : q ∈ d.side (faceSideIndex (bubblesAt f)))
    (u : MarkedDisc (Stage.boundaryStructure (E := E) (faceFibre (bubblesAt f)).1) 1
      (faceFibre (bubblesAt f)).2.2.1.val)
    (hu : (Quotient.mk _ u : DiscModuli (Stage.boundaryStructure (E := E) (faceFibre (bubblesAt f)).1) 1
      (faceFibre (bubblesAt f)).2.2.1.val) = (faceFibre (bubblesAt f)).2.2.2.val)
    (h : (nodeData (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      (.main 1 X x z d U) (.disc (faceFibre (bubblesAt f)).1 u.map)
      (q : OnePoint ℂ) ((markPoint u : ℂ) : OnePoint ℂ)).Valid _ _) :
    (Quotient.mk (buildingSetoid _ _) ⟨_, h⟩ : FullBuilding _ _) =
      stageDiscFaceBuilding G φ P s 1 X x z f :=
  mk_nodeData_eq_discFaceBuilding (stage_inputs G φ P s) X x z f d U hU hq u hu h

/-- **The base stage `P(∅)`** (a COMPONENT of `face-list--disc-limits`): the same identification. -/
theorem base_mk_eq_stageDiscFaceBuilding (X : Fin 2 → Option (Finset E))
    (x : ∀ i : Fin 1, (Stage.geometry G φ P ∅).Generators (X i.castSucc) (X i.succ))
    (z : (Stage.geometry G φ P ∅).Generators (X 0) (X (Fin.last 1)))
    (f : Floer.V2.StationaryBubbles (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) 1 X x z) (d : PolygonDomain 1)
    (U : FilledPolygon ((Stage.geometry G φ P ∅).expand 1 X d)
      (_root_.JainFirst.Pairwise.mixedStageLabels G ∘ FloerGeometry.sideLabels X) ((Stage.geometry G φ P ∅).endPaths X x z))
    (hU : ∀ y ∈ d.surface, U.solution.toFun y = z.val (chordParameter (unaryTime d y)))
    {q : ℂ} (hq : q ∈ d.side (faceSideIndex (bubblesAt f)))
    (u : MarkedDisc (Stage.boundaryStructure (E := E) (faceFibre (bubblesAt f)).1) 1
      (faceFibre (bubblesAt f)).2.2.1.val)
    (hu : (Quotient.mk _ u : DiscModuli (Stage.boundaryStructure (E := E) (faceFibre (bubblesAt f)).1) 1
      (faceFibre (bubblesAt f)).2.2.1.val) = (faceFibre (bubblesAt f)).2.2.2.val)
    (h : (nodeData (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E))
      (.main 1 X x z d U) (.disc (faceFibre (bubblesAt f)).1 u.map)
      (q : OnePoint ℂ) ((markPoint u : ℂ) : OnePoint ℂ)).Valid _ _) :
    (Quotient.mk (buildingSetoid _ _) ⟨_, h⟩ : FullBuilding _ _) =
      stageDiscFaceBuilding G φ P ∅ 1 X x z f :=
  stage_mk_eq_stageDiscFaceBuilding G φ P ∅ X x z f d U hU hq u hu h

end Stage

section Trine

open JainFirst.Unconditional.NativeRetainedUnaryGeometry

variable {ε : ℝ} (F : _root_.JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- **The local trine datum `S = F.data aL`** (a COMPONENT of `face-list--disc-limits`): the same
identification with the local face building `trineDiscFaceBuilding F aL 1 X x z f`, for a face on either
label. -/
theorem trine_mk_eq_trineDiscFaceBuilding (X : Fin 2 → Bool)
    (x : ∀ i : Fin 1, (Trine.geometry F aL).Generators (X i.castSucc) (X i.succ))
    (z : (Trine.geometry F aL).Generators (X 0) (X (Fin.last 1)))
    (f : Floer.V2.StationaryBubbles (Trine.geometry F aL) Trine.boundaryStructure
      Trine.boundaryMaslov 1 X x z) (d : PolygonDomain 1)
    (U : FilledPolygon ((Trine.geometry F aL).expand 1 X d)
      (Floer.stripLabels _root_.JainFirst.Pairwise.TrineAmbient.globalTrine
        _root_.JainFirst.Pairwise.TrineAmbient.globalEquators ∘ FloerGeometry.sideLabels X)
      ((Trine.geometry F aL).endPaths X x z))
    (hU : ∀ y ∈ d.surface, U.solution.toFun y = z.val (chordParameter (unaryTime d y)))
    {q : ℂ} (hq : q ∈ d.side (faceSideIndex (bubblesAt f)))
    (u : MarkedDisc (Trine.boundaryStructure (faceFibre (bubblesAt f)).1) 1
      (faceFibre (bubblesAt f)).2.2.1.val)
    (hu : (Quotient.mk _ u : DiscModuli (Trine.boundaryStructure (faceFibre (bubblesAt f)).1) 1
      (faceFibre (bubblesAt f)).2.2.1.val) = (faceFibre (bubblesAt f)).2.2.2.val)
    (h : (nodeData (Trine.geometry F aL) Trine.boundaryStructure
      (.main 1 X x z d U) (.disc (faceFibre (bubblesAt f)).1 u.map)
      (q : OnePoint ℂ) ((markPoint u : ℂ) : OnePoint ℂ)).Valid _ _) :
    (Quotient.mk (buildingSetoid _ _) ⟨_, h⟩ : FullBuilding _ _) =
      trineDiscFaceBuilding F aL 1 X x z f :=
  mk_nodeData_eq_discFaceBuilding (trine_inputs F aL) X x z f d U hU hq u hu h

end Trine

end JainFirst.Unconditional.DiscLimits
