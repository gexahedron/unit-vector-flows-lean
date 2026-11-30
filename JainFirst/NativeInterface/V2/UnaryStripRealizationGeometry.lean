module

public import JainFirst.NativeInterface.V2.UnaryConfigurationFill
import all JainFirst.NativeInterface.V2.UnaryConfigurationStripTopology
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Strip
import all JainFirst.Floer.UnaryStripFullChart
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Milestones
import all JainFirst.NativeInterface.V2.Strips

/-! The same native unary configurations and native nonstationary strips
give homeomorphic original quotients. -/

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

local notation "forward" => unaryConfigurationModuliMap D a b input output hData
local notation "fill" => unaryConfigurationOfStrip D a b input output hData d hLa hLb

private theorem unaryConfigurationFill_relation (u v : V)
    (h : (stripTranslation input output).r u v) :
    (D.configurationSetoid X x output).r (fill u) (fill v) := by
  apply (unaryConfigurationStrip_relation_iff D a b input output hData (fill u) (fill v)).2
  obtain ⟨r,hr⟩ := h
  refine ⟨r,fun s t ↦ ?_⟩
  rw [unaryConfigurationStrip_ofStrip_map D a b input output hData d hLa hLb u,
    unaryConfigurationStrip_ofStrip_map D a b input output hData d hLa hLb v]
  exact hr s t

private def unaryConfigurationModuliFill : StripModuli input output → D.Moduli X x output :=
  Quotient.map fill (unaryConfigurationFill_relation D a b input output hData d hLa hLb)

private theorem unaryConfigurationModuliFill_rightInverse :
    RightInverse (unaryConfigurationModuliFill D a b input output hData d hLa hLb) forward := by
  intro q
  induction q using Quotient.inductionOn with
  | h v =>
    change Quotient.mk (stripTranslation input output)
      (unaryConfigurationStrip D a b input output hData (fill v)) =
        Quotient.mk (stripTranslation input output) v
    apply Quotient.sound
    refine ⟨0,fun s t ↦ ?_⟩
    rw [unaryConfigurationStrip_ofStrip_map D a b input output hData d hLa hLb v, add_zero]

/-- The homeomorphism of original quotient topologies, obtained from actual
closed-map pullback and actual filling on a fixed marked source. -/
def unaryConfigurationModuliHomeomorph : D.Moduli X x output ≃ₜ StripModuli input output where
  toFun := forward
  invFun := unaryConfigurationModuliFill D a b input output hData d hLa hLb
  left_inv u := (unaryConfigurationModuliMap_injective D a b input output hData)
    (unaryConfigurationModuliFill_rightInverse D a b input output hData d hLa hLb (forward u))
  right_inv := unaryConfigurationModuliFill_rightInverse D a b input output hData d hLa hLb
  continuous_toFun := continuous_unaryConfigurationModuliMap D a b input output hData
  continuous_invFun := continuous_quot_map
    (unaryConfigurationFill_relation D a b input output hData d hLa hLb)
    (continuous_unaryConfigurationOfStrip D a b input output hData d hLa hLb)

include hData d hLa hLb in
/-- Actual closed branes and the genuine unary marked data give the full V2
realization, with its original class, energy and physical-map clauses. -/
theorem unaryStripRealization_of_actualMarkedData : UnaryStripRealization D a b := by
  intro x₀ z₀
  let e := unaryConfigurationModuliHomeomorph D a b x₀ z₀ hData d hLa hLb
  refine ⟨e,fun u ↦ ?_⟩
  let v := unaryConfigurationStrip D a b x₀ z₀ hData u
  obtain ⟨_,hE,hC,hMap⟩ := unaryConfigurationStrip_readback D a b x₀ z₀ hData u
  refine ⟨v,?_,hE.symm,hC,(unaryFullStripHomeomorph u.val.1).symm,fun w ↦ ?_⟩
  · change unaryConfigurationModuliMap D a b x₀ z₀ hData
      (moduliPoint D ![a,b] (unaryInputs D a b x₀) z₀ u) = _
    unfold unaryConfigurationModuliMap moduliPoint stripPoint
    rfl
  · let q := (unaryFullStripHomeomorph u.val.1).symm w
    have hq : unaryFullStripChart u.val.1 q.val = w.val :=
      congrArg Subtype.val ((unaryFullStripHomeomorph u.val.1).apply_symm_apply w)
    exact ((congrArg u.val.2.solution.toFun hq).symm.trans (hMap q.property).symm)

end JainFirst.NativeInterface.V2
