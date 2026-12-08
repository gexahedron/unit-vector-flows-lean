module

public import JainFirst.Floer.CompactControlledEmbeddedRetracts
public import JainFirst.Floer.SignedSquareHomotopy
public import JainFirst.Native.StripShiftQuotientTopology
public import JainFirst.Unconditional.NativeStripConvergence.Main
public import JainFirst.NativeInterface.V2.UnaryConfigurationFill
import all JainFirst.NativeInterface.V2.NormalizedActualUnaryStripClass
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.Analysis

/-! Original integral labels are locally constant on each actual
fixed-chord quotient, via fixed-end labelled homotopy of compact maps. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.UnaryStrip NativeInterface.V2
  JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096

variable {E H M O W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {a b : O}
  {input output : D.Generators a b}

local notation "A" => D.pairData a b
local notation "N" => Subtype (fun u : Floer.Strip (D := D.pairData a b) input output ↦ Floer.Strip.Nonstationary u)
local notation "X" => (![a,b] : Fin 2 → O)
local notation "x" => unaryInputs D a b input

/-- Compactified actual maps on the same two branes and with the same
complete chord paths have the same globally labelled class when close. -/
theorem exists_close_native_full_class_eq
    (R : SquareNeighborhoodRetracts M W (L a) (L b))
    (h₀ : IsCompact (L a)) (h₁ : IsCompact (L b)) :
    ∃ ε > (0 : ℝ), ∀ u v : Strip A input output, dist u.map v.map < ε →
      stripClassWithLabels D a b u = stripClassWithLabels D a b v := by
  obtain ⟨ε,hε,hHom⟩ := R.exists_pos_fixed_end_homotopy h₀ h₁
  refine ⟨ε,hε,fun u v h ↦ ?_⟩
  obtain ⟨H,hL,hU,hFixed⟩ := hHom u.map v.map u.atLower u.atUpper v.atLower v.atUpper
    ((ContinuousMap.dist_lt_iff hε).1 h)
  have hOut (τ t : ChordInterval) : H (τ,(0,t)) = output.val t :=
    (hFixed 0 (fun q ↦ (u.atOutput q).trans (v.atOutput q).symm) τ t).trans (u.atOutput t)
  have hIn (τ t : ChordInterval) : H (τ,(1,t)) = input.val t :=
    (hFixed 1 (fun q ↦ (u.atInput q).trans (v.atInput q).symm) τ t).trans (u.atInput t)
  rw [← signedSquareClass_eq_stripClassWithLabels D a b u,
    ← signedSquareClass_eq_stripClassWithLabels D a b v]
  exact signedSquareClass_eq_of_fixed_end_homotopy L a b u.map v.map
    u.atLower u.atUpper v.atLower v.atUpper H output.val input.val hL hU hOut hIn

omit [CompactSpace M] in
/-- Pulling the original moduli class along the actual quotient
homeomorphism reads the original labelled class on every representative. -/
theorem unaryQuotient_moduliClass_eq_stripClass
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D X d =
      ⟨UnaryStrip.polygonData A d,explicitPolygonExpansion (UnaryStrip.polygonData A d)⟩)
    (d : PolygonDomain 1) (h₀ : IsClosed (L a)) (h₁ : IsClosed (L b)) (u : N) :
    D.moduliClass X x output
      ((unaryConfigurationModuliHomeomorph D a b input output hData d h₀ h₁).symm
        (stripPoint A input output u)) = stripClassWithLabels D a b u.val := by
  let Q := unaryConfigurationModuliHomeomorph D a b input output hData d h₀ h₁
  let v := unaryConfigurationOfStrip D a b input output hData d h₀ h₁ u
  have hvMap := unaryConfigurationStrip_ofStrip_map D a b input output hData d h₀ h₁ u
  have hInj (w z : Strip A input output) (he : w.map = z.map) : w = z := by
    cases w
    cases z
    cases he
    rfl
  have hv : unaryConfigurationStrip D a b input output hData v = u :=
    Subtype.ext (hInj _ _ hvMap)
  have hQ : Q (moduliPoint D X x output v) = stripPoint A input output u :=
    (stripPoint_unaryConfigurationStrip hData input output d h₀ h₁ v).symm.trans
      (congrArg (stripPoint A input output) hv)
  change D.moduliClass X x output (Q.symm (stripPoint A input output u)) = _
  rw [← hQ,Homeomorph.symm_apply_apply]
  unfold moduliPoint
  change D.configurationClass X x output v = _
  rw [(unaryConfigurationStrip_readback D a b input output hData v).2.2.1,hv]

/-- The full signed class fibre is open in the original native strip
quotient with its given topology, not in a replacement topology. -/
theorem isOpen_nativeQuotient_class_fibre
    (R : SquareNeighborhoodRetracts M W (L a) (L b))
    (h₀ : IsCompact (L a)) (h₁ : IsCompact (L b))
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D X d =
      ⟨UnaryStrip.polygonData A d,explicitPolygonExpansion (UnaryStrip.polygonData A d)⟩)
    (d : PolygonDomain 1) (B : NativeInterface.RelativeClass L) :
    IsOpen {q : StripModuli input output |
      D.moduliClass X x output
        ((unaryConfigurationModuliHomeomorph D a b input output hData d h₀.isClosed h₁.isClosed).symm q) = B} := by
  apply (isQuotientMap_stripPoint A input output).isCoinducing.isOpen_preimage.1
  have hSet : (stripPoint A input output) ⁻¹'
      {q : StripModuli input output | D.moduliClass X x output
        ((unaryConfigurationModuliHomeomorph D a b input output hData d h₀.isClosed h₁.isClosed).symm q) = B} =
      {u : N | stripClassWithLabels D a b u.val = B} := by
    ext u
    simp only [mem_preimage,mem_ofPred_eq,
      unaryQuotient_moduliClass_eq_stripClass hData d h₀.isClosed h₁.isClosed u]
  rw [hSet]
  obtain ⟨ε,hε,hClass⟩ := exists_close_native_full_class_eq
    (D := D) (input := input) (output := output) R h₀ h₁
  refine isOpen_iff_mem_nhds.2 fun u hu ↦ ?_
  have hCont : Continuous (fun v : N ↦ v.val.map) :=
    (continuous_induced_dom : Continuous (fun v : Strip A input output ↦ v.map)).comp
      continuous_subtype_val
  have hN : (fun v : N ↦ v.val.map) ⁻¹' ball u.val.map ε ∈ 𝓝 u :=
    hCont.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
  refine mem_of_superset hN fun v hv ↦ ?_
  exact (hClass v.val u.val hv).trans hu

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.exists_close_native_full_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.exists_close_native_full_class_eq

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.unaryQuotient_moduliClass_eq_stripClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.unaryQuotient_moduliClass_eq_stripClass

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.isOpen_nativeQuotient_class_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.isOpen_nativeQuotient_class_fibre
