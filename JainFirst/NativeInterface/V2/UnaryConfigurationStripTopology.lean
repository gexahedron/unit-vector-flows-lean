module

public import JainFirst.NativeInterface.V2.UnaryConfigurationStripConversion
public import JainFirst.Floer.UnaryStripExpandedTopology
public import JainFirst.Floer.UnaryStripTranslation
public import JainFirst.Floer.Cards.ClassInvariant3
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Strips

/-! The actual conversion is continuous and exactly preserves and reflects
the relations used in the two native quotients. -/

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

/-- The original filled map in the native compactified strip coordinates. -/
def unaryConfigurationStrip (u : U) : V := by
  obtain h := exists_unaryConfiguration_strip_of_actualMarkedData D a b
    (input := input) (output := output) hData u
  exact h.choose

/-- Read back the actual converted map, its energy and its normalized class. -/
theorem unaryConfigurationStrip_readback (u : U) :
    let v := unaryConfigurationStrip D a b input output hData u
    v.val.map = u.val.2.map.comp (expandedUnaryStripSlice u.val.1) ∧
    v.val.energy = u.val.2.solution.energy ∧
    D.configurationClass X x output u = stripClassWithLabels D a b v.val ∧
    EqOn (stripMap v.val.map)
      (u.val.2.solution.toFun ∘ unaryFullStripChart u.val.1) closedStrip := by
  unfold unaryConfigurationStrip
  exact (exists_unaryConfiguration_strip_of_actualMarkedData D a b
    (input := input) (output := output) hData u).choose_spec

/-- The converted representative is continuous in the actual angle and map topology. -/
theorem continuous_unaryConfigurationStrip :
    Continuous (unaryConfigurationStrip D a b input output hData) := by
  apply Continuous.subtype_mk
  apply continuous_induced_rng.2
  have hSource : Continuous (fun u : U ↦ (u.val.1.angle,u.val.2.map)) :=
    continuous_induced_dom
  have hd : Continuous (fun u : U ↦ u.val.1) :=
    continuous_induced_rng.2 (continuous_fst.comp hSource)
  have hm : Continuous (fun u : U ↦ u.val.2.map) := continuous_snd.comp hSource
  change Continuous (fun u : U ↦ (unaryConfigurationStrip D a b input output hData u).val.map)
  have he : (fun u : U ↦ (unaryConfigurationStrip D a b input output hData u).val.map) =
      fun u : U ↦ u.val.2.map.comp (expandedUnaryStripSlice u.val.1) :=
    funext fun u ↦ (unaryConfigurationStrip_readback D a b input output hData u).1
  rw [he]
  exact continuous_comp_expandedUnaryStripSlice hd hm

private theorem unaryConfigurationStrip_at (u : U) (s : ℝ) (t : ChordInterval) :
    (unaryConfigurationStrip D a b input output hData u).val.map (stripParameter s,t) =
      u.val.2.solution.toFun (unaryFullStripChart u.val.1 (s,t)) := by
  have h := (unaryConfigurationStrip_readback D a b input output hData u).2.2.2
    (show (s,(t : ℝ)) ∈ closedStrip from t.property)
  simpa only [stripMap, Function.comp_apply,
    projIcc_of_mem zero_le_one t.property] using h

/-- A single translation of the converted strips is equivalent to one marked
biholomorphism of the original domains, with their normalized classes. -/
theorem unaryConfigurationStrip_relation_iff (u v : U) :
    (D.configurationSetoid X x output).r u v ↔
      (stripTranslation input output).r
        (unaryConfigurationStrip D a b input output hData u)
        (unaryConfigurationStrip D a b input output hData v) := by
  constructor
  · rintro ⟨⟨f,hf,hm⟩,_⟩
    obtain ⟨r,hr⟩ := unaryFullStripChart_equivariant u.val.1 v.val.1 f hf
    refine ⟨r, fun s t ↦ ?_⟩
    rw [unaryConfigurationStrip_at, unaryConfigurationStrip_at]
    exact (hm ((unaryFullStripChart_bijOn u.val.1).mapsTo t.property)).trans
      (congrArg v.val.2.solution.toFun (hr (s,t) t.property))
  · rintro ⟨r,hr⟩
    obtain ⟨f,hf,he⟩ := exists_unaryFullStripChart_shift u.val.1 v.val.1 r
    have hm : (polygonReparametrization (D.polygonData 1 X)
        (L ∘ FloerGeometry.sideLabels X) (D.endPaths X x output)).r
          (D.forgetExpansion X x output u) (D.forgetExpansion X x output v) := by
      refine ⟨f,hf,fun z hz ↦ ?_⟩
      obtain ⟨⟨s,t⟩,ht,htz⟩ := (unaryFullStripChart_bijOn u.val.1).surjOn hz
      let t' : ChordInterval := ⟨t,ht⟩
      have h := hr s t'
      rw [unaryConfigurationStrip_at, unaryConfigurationStrip_at] at h
      change u.val.2.solution.toFun z = v.val.2.solution.toFun (f.toFun z)
      rw [← htz, he (s,t) ht]
      exact h
    exact ⟨hm, D.classInvariant 1 X x output u v hm⟩

/-- The geometric map on the two actual native quotients. -/
def unaryConfigurationModuliMap : D.Moduli X x output → StripModuli input output :=
  Quotient.map (unaryConfigurationStrip D a b input output hData)
    (fun _ _ h ↦ (unaryConfigurationStrip_relation_iff D a b input output hData _ _).1 h)

/-- The map descends continuously to the native unparametrized spaces. -/
theorem continuous_unaryConfigurationModuliMap :
    Continuous (unaryConfigurationModuliMap D a b input output hData) :=
  continuous_quot_map
    (fun u v h ↦ (unaryConfigurationStrip_relation_iff D a b input output hData u v).1 h)
    (continuous_unaryConfigurationStrip D a b input output hData)

/-- Distinct polygon orbits have distinct strip orbits. -/
theorem unaryConfigurationModuliMap_injective :
    Injective (unaryConfigurationModuliMap D a b input output hData) := by
  intro y z
  induction y using Quotient.inductionOn with
  | h u =>
    induction z using Quotient.inductionOn with
    | h v =>
      intro h
      exact Quotient.sound ((unaryConfigurationStrip_relation_iff D a b input output hData u v).2
        (Quotient.exact h))

end JainFirst.NativeInterface.V2
