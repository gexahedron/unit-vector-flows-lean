module

public import JainFirst.Unconditional.DiscFaceBuildings.Data
public import JainFirst.Unconditional.EquationData.Translation
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.LagrangianBoundaryEnergy
import all JainFirst.Floer.UnaryStripPerturbations

/-!
# Independence of the face building under actual geometric reparametrizations

Blueprint action `ordinary-low-dimensional-compactification--disc-face-buildings`.

Two face data `discFaceData … z d q l δ` and `discFaceData … z d' q' l δ'` of the same chord `z` and
label `l`, with node flags `q`, `q'` on the same side of `d`, `d'`, and discs `δ`, `δ'` related by a disc
automorphism `φ` fixing `1` (`δ = δ' ∘ φ` on the closed disc) with the same class, are related by ONE
generating step `BuildingReparametrizes` of the published building quotient
(`discFaceData_reparametrizes`):

* on the root, the literal strip translation `levelGauge d' d c` (`StripGauge`), `c` the difference of
  the strip lengths of `q'` and `q`; it maps the punctured disc, the sides, the punctures and the node
  flag of `d` to those of `d'`, preserves the stationary map (same strip time) and the native data
  (`EquationData.levelGaugeInvariant`);
* on the disc, the Möbius matrix `discGL φ` of `φ` (`StripGauge.exists_discGL`), acting as a sphere
  automorphism; it preserves the closed disc, its boundary, the map and the flag `1`;
* the energies agree (the root has energy `0`; the disc areas agree by `Disc.area_precompose`) and the
  classes agree (the root class is `0`; the disc classes are equal).
-/

@[expose] public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscFaceBuildings

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### The strip translation between two unary domains -/

/-- The translation back by `-c` is inverse to the translation by `c` on the punctured disc. -/
theorem levelGauge_levelGauge_neg (d d' : PolygonDomain 1) (c : ℝ) {y : ℂ} (hy : y ∈ d'.surface) :
    levelGauge d' d c (levelGauge d d' (-c) (y : OnePoint ℂ)) = (y : OnePoint ℂ) := by
  obtain ⟨p, hp, rfl⟩ := (unaryFullStripChart_bijOn d').surjOn hy
  rw [levelGauge_chart d d' (-c) hp,
    levelGauge_chart d' d c (show (p.1 + -c, p.2) ∈ closedStrip from hp)]
  congr 2
  ext <;> simp

/-- The strip translation maps the punctured disc of `d` onto that of `d'`. -/
theorem levelGauge_image_surface (d d' : PolygonDomain 1) (c : ℝ) :
    levelGauge d' d c '' ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' d.surface) =
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' d'.surface := by
  refine (levelGauge_mapsTo_surface d' d c).image_subset.antisymm ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨_, levelGauge_mapsTo_surface d d' (-c) ⟨y, hy, rfl⟩, levelGauge_levelGauge_neg d d' c hy⟩

/-- The strip translation maps each side of `d` onto the same side of `d'`. -/
theorem levelGauge_image_sides {O : Type} (d d' : PolygonDomain 1) (c : ℝ) (lab : Fin 2 → O)
    (a : O) :
    levelGauge d' d c '' ((fun w : ℂ ↦ (w : OnePoint ℂ)) ''
        {x | ∃ i, lab i = a ∧ x ∈ d.side i}) =
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' {x | ∃ i, lab i = a ∧ x ∈ d'.side i} := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, ⟨i, hi, hx⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, hi, affineRead_levelGauge_side d' d c hx⟩,
      coe_affineRead_levelGauge d' d c (d.side_subset_surface i hx)⟩
  · rintro _ ⟨y, ⟨i, hi, hy⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨i, hi, affineRead_levelGauge_side d d' (-c) hy⟩, rfl⟩, ?_⟩
    dsimp only
    rw [coe_affineRead_levelGauge d d' (-c) (d'.side_subset_surface i hy)]
    exact levelGauge_levelGauge_neg d d' c (d'.side_subset_surface i hy)

/-- The strip translation by the difference of the strip lengths sends a boundary point to a boundary
point of the same strip time. -/
theorem levelGauge_flag {d d' : PolygonDomain 1} {q q' : ℂ} (hq : q ∈ d.surface)
    (hq' : q' ∈ d'.surface) (ht : unaryTime d q = unaryTime d' q') :
    levelGauge d' d ((unaryStripCoordinate d' q').1 - (unaryStripCoordinate d q).1)
      (q : OnePoint ℂ) = (q' : OnePoint ℂ) := by
  rw [levelGauge_coe_surface d' d _ hq]
  congr 1
  conv_rhs => rw [← unaryStripChart_coordinate d' hq']
  congr 1
  refine Prod.ext ?_ ht
  ring

/-! ### The Möbius extension of a disc automorphism -/

/-- The sphere automorphism of the Möbius matrix of a disc automorphism. -/
def discGauge (φ : DiscAutomorphism) : SphereAutomorphism :=
  Diffeomorph.constSmul 𝓘(ℂ) ∞ (discGL φ)

theorem discGauge_coe (φ : DiscAutomorphism) {z : ℂ} (hz : z ∈ closedDisc) :
    discGauge φ (z : OnePoint ℂ) = (φ.toFun z : OnePoint ℂ) := by
  rw [discGauge, Diffeomorph.constSmul_apply]
  exact discGL_smul φ hz

/-- The Möbius extension maps the closed disc onto itself. -/
theorem discGauge_image_closedDisc (φ : DiscAutomorphism) :
    discGauge φ '' ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' closedDisc) =
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' closedDisc := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, φ.mapsTo_closed hx, (discGauge_coe φ hx).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨_, ⟨_, φ.mapsTo_closed_inv hy, rfl⟩, ?_⟩
    rw [discGauge_coe φ (φ.mapsTo_closed_inv hy), φ.inverse.2 hy]

/-- The Möbius extension maps the boundary circle onto itself. -/
theorem discGauge_image_discBoundary (φ : DiscAutomorphism) :
    discGauge φ '' ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' discBoundary) =
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' discBoundary := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, φ.boundary hx, (discGauge_coe φ (sphere_subset_closedBall hx)).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨_, ⟨_, φ.boundary_inv hy, rfl⟩, ?_⟩
    rw [discGauge_coe φ (sphere_subset_closedBall (φ.boundary_inv hy)),
      φ.inverse.2 (sphere_subset_closedBall hy)]

/-- The area of a disc depends only on its values on the closed disc. -/
theorem disc_area_congr {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {L : Set M} (form : SmoothTwoForm I M) {u w : Disc I L}
    (h : EqOn u w closedDisc) : u.area form = w.area form := by
  unfold Disc.area
  refine MeasureTheory.setIntegral_congr_fun measurableSet_closedBall fun z hz ↦ ?_
  unfold boundaryAreaDensity
  rw [h hz, mfderivWithin_congr (fun y hy ↦ h hy) (h hz)]
  rfl

/-- Discs related by a disc automorphism on the closed disc have the same area. -/
theorem disc_area_eq_of_reparam {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {L : Set M} (form : SmoothTwoForm I M) {u w : Disc I L}
    (φ : DiscAutomorphism) (h : EqOn u (w ∘ φ.toFun) closedDisc) :
    u.area form = w.area form :=
  (disc_area_congr form (u := u) (w := w.precompose φ) h).trans (Disc.area_precompose form w φ)

/-! ### The generating reparametrization -/

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-- **One generating step of the building quotient between two face data** of the same chord and
label: the strip translation on the root, the Möbius extension of the disc reparametrization on the
disc. -/
theorem discFaceData_reparametrizes (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (z : D.Generators a b) {d d' : PolygonDomain 1} {upper : Bool} {q q' : ℂ}
    (hq : q ∈ d.side (sideIndex upper)) (hq' : q' ∈ d'.side (sideIndex upper)) {l : O}
    (δ δ' : HolomorphicDisc I (L l) (J l)) (φ : DiscAutomorphism)
    (hφ : EqOn δ.val (δ'.val ∘ φ.toFun) closedDisc) (hφ1 : φ.toFun 1 = 1)
    (hcl : δ.val.relClass = δ'.val.relClass)
    (hv : (discFaceData D J hData hL z d q l δ).Valid D J)
    (hv' : (discFaceData D J hData hL z d' q' l δ').Valid D J) :
    BuildingReparametrizes D J ⟨discFaceData D J hData hL z d q l δ, hv⟩
      ⟨discFaceData D J hData hL z d' q' l δ', hv'⟩ := by
  classical
  have hqs : q ∈ d.surface := d.side_subset_surface _ hq
  have hqs' : q' ∈ d'.surface := d'.side_subset_surface _ hq'
  have ht : unaryTime d q = unaryTime d' q' :=
    (unaryTime_of_mem_sideIndex hq).trans (unaryTime_of_mem_sideIndex hq').symm
  set c : ℝ := (unaryStripCoordinate d' q').1 - (unaryStripCoordinate d q).1 with hc
  have hP := unaryStripData_of_marked hData a b
  refine ⟨Equiv.refl _, ![levelGauge d' d c, discGauge φ], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Sources.
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact levelGauge_image_surface d d' c
    · exact discGauge_image_closedDisc φ
  · -- Maps.
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      change (stationaryFill D hData hL z d).solution.toFun x =
        (stationaryRoot D J hData hL z d').map D J (levelGauge d' d c (x : OnePoint ℂ))
      rw [← coe_affineRead_levelGauge d' d c hx]
      change (stationaryFill D hData hL z d).solution.toFun x =
        (stationaryFill D hData hL z d').solution.toFun (affineRead (levelGauge d' d c) x)
      rw [stationaryFill_apply, stationaryFill_apply, unaryTime_affineRead_levelGauge d' d c hx]
    · rintro _ ⟨x, hx, rfl⟩
      change δ.val x = (BuildingComponent.disc l δ' : BuildingComponent D J).map D J
        (discGauge φ (x : OnePoint ℂ))
      rw [discGauge_coe φ hx]
      exact hφ hx
  · -- Sides.
    refine Fin.forall_fin_two.2 ⟨fun a' ↦ ?_, fun a' ↦ ?_⟩
    · exact levelGauge_image_sides d d' c _ a'
    · change discGauge φ '' (if a' = l then (fun z : ℂ ↦ (z : OnePoint ℂ)) '' discBoundary else ∅) =
        (if a' = l then (fun z : ℂ ↦ (z : OnePoint ℂ)) '' discBoundary else ∅)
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
        refine ⟨(d'.puncture ⟨i, hi⟩ : OnePoint ℂ), ?_, levelGauge_puncture d' d c ⟨i, hi⟩⟩
        change (if h : i < 1 + 1 then some (d'.puncture ⟨i, h⟩ : OnePoint ℂ) else none) = _
        simp only [hi, ↓reduceDIte]
    · exact absurd hp (by simp [BuildingComponent.endPoint, discFaceData])
  · -- Perturbation data.
    refine Fin.forall_fin_two.2 ⟨fun x hx w y ↦ ?_, fun x hx w y ↦ ⟨rfl, rfl⟩⟩
    have hxs : x ∈ d.surface := by
      obtain ⟨x', hx', he⟩ := hx
      rwa [← OnePoint.coe_injective he]
    have hinv := EquationData.levelGaugeInvariant (D.pairData a b) d' d c x hxs w y
    change NativeInterface.oneForm (D.polygonData 1 ![a, b] d) x w y =
        NativeInterface.oneForm (D.polygonData 1 ![a, b] d') (affineRead (levelGauge d' d c) x)
          (fderiv ℝ (affineRead (levelGauge d' d c)) x w) y ∧
      ((D.polygonData 1 ![a, b] d).complexStructure x).toEndomorphism y =
        ((D.polygonData 1 ![a, b] d').complexStructure
          (affineRead (levelGauge d' d c) x)).toEndomorphism y
    rw [hP d, hP d']
    exact ⟨hinv.1.symm, hinv.2.symm⟩
  · -- Links.
    intro i
    obtain ⟨iv, hiv⟩ := i
    obtain rfl : iv = 0 := by
      change iv < 1 at hiv
      omega
    refine ⟨⟨0, hiv⟩, rfl, rfl, ?_⟩
    change levelGauge d' d c (q : OnePoint ℂ) = (q' : OnePoint ℂ) ∧
      discGauge φ ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)
    refine ⟨levelGauge_flag hqs hqs' ht, ?_⟩
    rw [discGauge_coe φ (by simp), hφ1]
  · refine ⟨?_, ?_⟩
    · -- Energy.
      change ∑ v : Fin 2, ((discFaceData D J hData hL z d q l δ).component v).energy D J =
        ∑ v : Fin 2, ((discFaceData D J hData hL z d' q' l δ').component v).energy D J
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      change (stationaryFill D hData hL z d).solution.energy + δ.val.area form =
        (stationaryFill D hData hL z d').solution.energy + δ'.val.area form
      rw [stationaryFill_energy, stationaryFill_energy, disc_area_eq_of_reparam form φ hφ]
    · -- Class.
      change ∑ v : Fin 2, ((discFaceData D J hData hL z d q l δ).component v).class D J =
        ∑ v : Fin 2, ((discFaceData D J hData hL z d' q' l δ').component v).class D J
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      change (stationaryFill D hData hL z d).normalizedPolygonClassWithLabels L
            (FloerGeometry.sideLabels ![a, b]) +
          JainFirst.PolygonClass.disc (X := TopCat.of M) L l δ.val.relClass =
        (stationaryFill D hData hL z d').normalizedPolygonClassWithLabels L
            (FloerGeometry.sideLabels ![a, b]) +
          JainFirst.PolygonClass.disc (X := TopCat.of M) L l δ'.val.relClass
      rw [stationaryFill_class, stationaryFill_class, hcl]

/-- Consequently the two face data have the same point in the published building quotient. -/
theorem discFaceData_mk_eq (hData : UnaryMarkedStripData D) (hL : ∀ a, IsClosed (L a))
    {a b : O} (z : D.Generators a b) {d d' : PolygonDomain 1} {upper : Bool} {q q' : ℂ}
    (hq : q ∈ d.side (sideIndex upper)) (hq' : q' ∈ d'.side (sideIndex upper)) {l : O}
    (δ δ' : HolomorphicDisc I (L l) (J l)) (φ : DiscAutomorphism)
    (hφ : EqOn δ.val (δ'.val ∘ φ.toFun) closedDisc) (hφ1 : φ.toFun 1 = 1)
    (hcl : δ.val.relClass = δ'.val.relClass)
    (hv : (discFaceData D J hData hL z d q l δ).Valid D J)
    (hv' : (discFaceData D J hData hL z d' q' l δ').Valid D J) :
    (Quotient.mk (buildingSetoid D J) ⟨discFaceData D J hData hL z d q l δ, hv⟩ : FullBuilding D J) =
      Quotient.mk (buildingSetoid D J) ⟨discFaceData D J hData hL z d' q' l δ', hv'⟩ :=
  Quotient.sound (Relation.EqvGen.rel _ _
    (discFaceData_reparametrizes D J hData hL z hq hq' δ δ' φ hφ hφ1 hcl hv hv'))

end JainFirst.Unconditional.DiscFaceBuildings
