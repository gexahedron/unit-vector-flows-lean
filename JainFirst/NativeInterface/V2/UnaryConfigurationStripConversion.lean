module

public import JainFirst.NativeInterface.V2.NormalizedActualUnaryStripConversion
public import JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
public import JainFirst.Floer.SplitProductIsolatedFactors
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.V2.Perturbations

/-! The literal native unary configurations use the already constructed
filled-polygon to strip map at their original marked datum. -/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (L : O → Set M)

private abbrev UnaryData (d : PolygonDomain 1) :=
  (Σ Q : PolygonData d form, PolygonExpansion Q) ×
    ((Fin 2 → O) × (Fin 2 → C(ChordInterval,M)))

private def unaryFilledCarrier {d : PolygonDomain 1} (s : UnaryData (form := form) (O := O) d) :=
  FilledPolygon s.1.2 (L ∘ s.2.1) s.2.2

private theorem unaryFilledCarrier_cast {d : PolygonDomain 1}
    {s s' : UnaryData (form := form) (O := O) d} (h : s = s')
    (u : unaryFilledCarrier L s) :
    let v := cast (congrArg (unaryFilledCarrier L) h) u
    v.map = u.map ∧ v.solution.toFun = u.solution.toFun ∧
      v.solution.energy = u.solution.energy ∧
      v.normalizedPolygonClassWithLabels L s'.2.1 =
        u.normalizedPolygonClassWithLabels L s.2.1 := by
  subst s'
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem strip_nonstationary_of_posEnergy {A : StripData form} {L₀ L₁ : Set M}
    {a a' : HamiltonianChord A L₀ L₁} (v : Floer.Strip A a a') (hv : 0 < v.energy) :
    v.Nonstationary := by
  by_contra hn
  have h := (SplitProduct.stationaryStrip_iff_not_nonstationary A v).2 hn
  have he := SplitProduct.stationaryStrip_endpoints A v h
  subst a'
  rw [chordStationaryStrip_unique A a v h, chordStationaryStrip_energy] at hv
  exact (lt_irrefl _) hv

variable {L} (D : Geometry (form := form) L) (a b : O)
  {input output : D.Generators a b}

/-- A native filled configuration on the actual unary datum produces a
nonstationary native strip, with the same map, energy and normalized class. -/
theorem exists_unaryConfiguration_strip_of_actualMarkedData
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a,b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (u : D.Configurations ![a,b] (unaryInputs D a b input) output) :
    ∃ v : {v : Strip input output // v.Nonstationary},
      v.val.map = u.val.2.map.comp (expandedUnaryStripSlice u.val.1) ∧
      v.val.energy = u.val.2.solution.energy ∧
      u.val.2.normalizedPolygonClassWithLabels L (FloerGeometry.sideLabels ![a,b]) =
        stripClassWithLabels D a b v.val ∧
      EqOn (stripMap v.val.map)
        (u.val.2.solution.toFun ∘ unaryFullStripChart u.val.1) closedStrip := by
  let d := u.val.1
  let s : UnaryData (form := form) (O := O) d :=
    (unaryMarkedData D ![a,b] d,
      (FloerGeometry.sideLabels ![a,b], D.endPaths ![a,b] (unaryInputs D a b input) output))
  let Q := UnaryStrip.polygonData (D.pairData a b) d
  let s' : UnaryData (form := form) (O := O) d :=
    (⟨Q,explicitPolygonExpansion Q⟩, (![b,a], UnaryStrip.unaryEndPaths input output))
  have hs : s = s' := Prod.ext (hData d)
    (Prod.ext (unary_sideLabels_eq a b) (unary_endPaths_eq D a b input output))
  let U : unaryFilledCarrier L s := u.val.2
  let U' := cast (congrArg (unaryFilledCarrier L) hs) U
  obtain ⟨hm,hf,he,hc⟩ := unaryFilledCarrier_cast L hs U
  change U'.map = u.val.2.map at hm
  change U'.solution.toFun = u.val.2.solution.toFun at hf
  change U'.solution.energy = u.val.2.solution.energy at he
  change U'.normalizedPolygonClassWithLabels L ![b,a] =
    u.val.2.normalizedPolygonClassWithLabels L (FloerGeometry.sideLabels ![a,b]) at hc
  obtain ⟨v,hvMap,hvEnergy,hvClass,hvPhysical⟩ := exists_normalizedActualUnaryStrip D a b d U'
  rw [hm] at hvMap
  rw [hf] at hvPhysical
  have hEnergy := hvEnergy.trans he
  have hPos : 0 < v.energy := hEnergy.symm ▸ u.property rfl
  exact ⟨⟨v,strip_nonstationary_of_posEnergy v hPos⟩,
    hvMap,hEnergy,hc.symm.trans hvClass,hvPhysical⟩

section SeededSource

variable [FiniteDimensional ℝ E]
  (pair : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (pair a b) (L a) (L b) → ZMod 2)
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  (η : ℕ → A → ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
    (fun p : A × ℂ × M ↦ η r p.1 p.2.1 p.2.2 v))
  (parameter : A) {O' : Type} (f : O' → O) (a' b' : O')

local notation "Selected" => Floer.V2.pullbackGeometry
  (blockSeedParameterGeometry η hη (blockFloerGeometry pair J hJ degree) parameter) f

/-- The literal chosen seeded source already meets the marked-data equation,
so every one of its native unary configurations gives the actual signed strip. -/
theorem exists_seededBlockUnaryConfiguration_strip
    {x y : (Selected).Generators a' b'}
    (u : (Selected).Configurations ![a',b'] (unaryInputs (Selected) a' b' x) y) :
    ∃ v : {v : Strip x y // v.Nonstationary},
      v.val.map = u.val.2.map.comp (expandedUnaryStripSlice u.val.1) ∧
      v.val.energy = u.val.2.solution.energy ∧
      u.val.2.normalizedPolygonClassWithLabels (L ∘ f) (FloerGeometry.sideLabels ![a',b']) =
        stripClassWithLabels (Selected) a' b' v.val ∧
      EqOn (stripMap v.val.map)
        (u.val.2.solution.toFun ∘ unaryFullStripChart u.val.1) closedStrip := by
  apply exists_unaryConfiguration_strip_of_actualMarkedData (Selected) a' b' _ u
  intro d
  exact blockSeedPullbackGeometry_unaryMarkedData pair J hJ degree η hη f a' b' parameter d

end SeededSource

end JainFirst.NativeInterface.V2
