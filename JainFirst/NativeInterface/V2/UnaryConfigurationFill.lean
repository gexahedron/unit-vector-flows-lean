module

public import JainFirst.NativeInterface.V2.UnaryConfigurationStripTopology
public import JainFirst.Floer.UnaryFilledPolygonOfStrip
import all JainFirst.Floer.UnaryFilledPolygonOfStrip
import all JainFirst.Floer.UnaryStripPolygonSolution
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback

/-! Fill an actual nonstationary strip at a fixed actual mark, continuously in
its compact-open map. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option autoImplicit false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : Geometry (form := form) L)
  (a b : O) (input output : D.Generators a b)

local notation "X" => (![a,b] : Fin 2 → O)
local notation "x" => unaryInputs D a b input
local notation "U" => D.Configurations X x output
local notation "V" => Subtype (fun v : Floer.Strip (D := D.pairData a b) input output ↦
  Floer.Strip.Nonstationary v)

variable (hData : ∀ d : PolygonDomain 1, unaryMarkedData D (![a,b] : Fin 2 → O) d =
  ⟨UnaryStrip.polygonData (D.pairData a b) d,
    explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
  (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))

include hData hLa hLb in
private theorem exists_unaryConfigurationOfStrip (v : V) :
    ∃ u : U, u.val.1 = d ∧ u.val.2.map = filledPolygonMapOfStrip d v.val ∧
      u.val.2.solution.energy = v.val.energy := by
  let State := (Σ Q : PolygonData d form, PolygonExpansion Q) ×
    ((Fin 2 → Set M) × (Fin 2 → C(ChordInterval,M)))
  let Carrier (s : State) := FilledPolygon s.1.2 s.2.1 s.2.2
  let Q := UnaryStrip.polygonData (D.pairData a b) d
  let s : State := (⟨Q,explicitPolygonExpansion Q⟩,
    (unarySideSets (L a) (L b), unaryEndPaths input output))
  let t : State := (unaryMarkedData D X d,
    (L ∘ FloerGeometry.sideLabels X, D.endPaths X x output))
  have hSide : unarySideSets (L a) (L b) = L ∘ FloerGeometry.sideLabels X := by
    rw [unary_sideLabels_eq a b]
    funext i
    fin_cases i <;> rfl
  have hst : s = t := Prod.ext (hData d).symm
    (Prod.ext hSide (unary_endPaths_eq D a b input output).symm)
  let p : Carrier s := filledPolygonOfStrip d v.val hLa hLb
  let q := cast (congrArg Carrier hst) p
  have hCast {s t : State} (e : s = t) (f : Carrier s) :
      let g := cast (congrArg Carrier e) f
      g.map = f.map ∧ g.solution.energy = f.solution.energy := by
    subst t
    exact ⟨rfl,rfl⟩
  obtain ⟨hm,he⟩ := hCast hst p
  have heq : q.solution.energy = v.val.energy := he.trans (polygonOfStrip_energy d v.val)
  have hn := v.val.energy_pos_of_nonstationary_hamiltonian v.property
  exact ⟨⟨⟨d,q⟩,fun _ ↦ heq.symm ▸ hn⟩,rfl,hm,heq⟩

/-- Use any fixed marked representative of the original unary source. -/
def unaryConfigurationOfStrip (v : V) : U :=
  Classical.choose (exists_unaryConfigurationOfStrip D a b input output hData d hLa hLb v)

/-- The original compactified inverse coordinates give the whole filled map. -/
theorem unaryConfigurationOfStrip_readback (v : V) :
    let u := unaryConfigurationOfStrip D a b input output hData d hLa hLb v
    u.val.1 = d ∧ u.val.2.map = filledPolygonMapOfStrip d v.val ∧
      u.val.2.solution.energy = v.val.energy :=
  Classical.choose_spec (exists_unaryConfigurationOfStrip D a b input output hData d hLa hLb v)

/-- At fixed marks, filling varies continuously with the actual compact-open strip map. -/
theorem continuous_unaryConfigurationOfStrip :
    Continuous (unaryConfigurationOfStrip D a b input output hData d hLa hLb) := by
  apply continuous_induced_rng.2
  change Continuous (fun v : V ↦
    ((unaryConfigurationOfStrip D a b input output hData d hLa hLb v).val.1.angle,
      (unaryConfigurationOfStrip D a b input output hData d hLa hLb v).val.2.map))
  have hEq : (fun v : V ↦
      ((unaryConfigurationOfStrip D a b input output hData d hLa hLb v).val.1.angle,
        (unaryConfigurationOfStrip D a b input output hData d hLa hLb v).val.2.map)) =
      fun v ↦ (d.angle,filledPolygonMapOfStrip d v.val) := by
    funext v
    obtain ⟨hMark,hMap,_⟩ := unaryConfigurationOfStrip_readback D a b input output hData d hLa hLb v
    exact Prod.ext (congrArg PolygonDomain.angle hMark) hMap
  rw [hEq]
  refine continuous_const.prodMk ?_
  apply ContinuousMap.continuous_of_continuous_uncurry
  let e := expandedUnaryStripHomeomorph (D.pairData a b) d
  have hm : Continuous (fun v : V ↦ v.val.map) :=
    continuous_induced_dom.comp continuous_subtype_val
  change Continuous (fun p : V × closedDisc ↦ p.1.val.map (e.symm p.2))
  exact continuous_eval.comp ((hm.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd))

/-- The directly filled configuration converts back to the original native map. -/
theorem unaryConfigurationStrip_ofStrip_map (v : V) :
    let u := unaryConfigurationOfStrip D a b input output hData d hLa hLb v
    (unaryConfigurationStrip D a b input output hData u).val.map = v.val.map := by
  dsimp only
  let u := unaryConfigurationOfStrip D a b input output hData d hLa hLb v
  obtain ⟨hMark,hMap,_⟩ := unaryConfigurationOfStrip_readback D a b input output hData d hLa hLb v
  change u.val.1 = d at hMark
  change u.val.2.map = filledPolygonMapOfStrip d v.val at hMap
  rw [(unaryConfigurationStrip_readback D a b input output hData u).1,hMap,hMark]
  ext z
  change v.val.map ((expandedUnaryStripHomeomorph (D.pairData a b) d).symm
    (expandedUnaryStripSlice d z)) = v.val.map z
  rw [← expandedUnaryStripHomeomorph_apply (D.pairData a b) d, Homeomorph.symm_apply_apply]

end JainFirst.NativeInterface.V2
