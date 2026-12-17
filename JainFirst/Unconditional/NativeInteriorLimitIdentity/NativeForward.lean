module

public import JainFirst.Unconditional.NativeInteriorLimitIdentity.OneLevelReadback
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.GlobalForward
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.BodyValues
public import JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Native.StripShiftQuotientTopology
public import JainFirst.NativeStripShiftMass
public import JainFirst.StripCompactnessRescaling
import all JainFirst.StripCompactnessRescaling

/-! The physical compact-body and energy clauses of a genuine one-level
limit recover the original native unary quotient, not a new topology. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer Floer.V4 Floer.UnaryStrip NativeInterface.V2 StripCompactness
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

variable {E H M O W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O} {input output : D.Generators a b}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {j₀ : N₀ → M} {j₁ : N₁ → M}

local notation "U" => D.Configurations ![a,b] (unaryInputs D a b input) output

/-- The forward implication for the genuine one-level compactification,
using the native local mass law of the fixed strip datum. -/
theorem native_quotient_tendsto_of_oneLevelFullConverges
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hω : form.IsSymplectic)
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L a = range j₀) (hL₁ : L b = range j₁)
    (hDisc : IsDiscrete (L a ∩ chordFlow (D.pairData a b) 0 1 ⁻¹' L b))
    (hMass : ∀ (u : ℕ → Strip (D.pairData a b) input output)
      (v : Strip (D.pairData a b) input output),
      TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v.complexMap atTop complexStrip →
      ∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip →
      Tendsto (fun n ↦ ∫ z in K, (u n).complexDensity z) atTop
        (𝓝 (∫ z in K, v.complexDensity z)))
    (hTP : TwoPointCharts I M) (hU : UnaryComponentStable D J)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a,b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (d : PolygonDomain 1) (u : ℕ → U) (v : U) (hend : a ≠ b ∨ output.val ≠ input.val)
    (h : FullConverges D J ![a,b] (unaryInputs D a b input) output u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 0) ![output,input] (singleLevel v)))) :
    Tendsto (fun n ↦ moduliPoint D ![a,b] (unaryInputs D a b input) output (u n))
      atTop (𝓝 (moduliPoint D ![a,b] (unaryInputs D a b input) output v)) := by
  have hc₀ : IsCompact (L a) := hL₀ ▸ isCompact_range hj₀.isEmbedding.continuous
  have hc₁ : IsCompact (L b) := hL₁ ▸ isCompact_range hj₁.isEmbedding.continuous
  let Q := unaryConfigurationModuliHomeomorph D a b input output hData d hc₀.isClosed hc₁.isClosed
  let p := unaryConfigurationStrip D a b input output hData
  obtain ⟨c,hBody,hE,-⟩ := oneLevelFullConverges_native_body_energy_class hTP hU hData u v hend h
  let w (n : ℕ) := shiftNativeStrip (D.pairData a b) input output (c n) (p (u n))
  have hBody' (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ closedStrip) :
      TendstoUniformlyOn (fun n ↦ stripMap (w n).val.map) (stripMap (p v).val.map) atTop K := by
    apply (hBody K hK hKS).congr
    filter_upwards [] with n x _
    change stripMap (p (u n)).val.map (x + (c n,0)) =
      stripMap (shiftNativeStrip (D.pairData a b) input output (c n) (p (u n))).val.map x
    rw [shiftNativeStrip_map,stripMap_compactStripShift]
    exact congrArg (stripMap (p (u n)).val.map)
      (Prod.ext rfl (add_zero x.2))
  have hE' : Tendsto (fun n ↦ (w n).val.energy) atTop (𝓝 (p v).val.energy) :=
    hE.congr fun n ↦ by
      change (p (u n)).val.energy = ((p (u n)).val.longitudinalShift (c n)).energy
      exact ((p (u n)).val.longitudinalShift_energy (c n)).symm
  have hMap := oneLevel_compactified_tendsto_of_body_energy he he' hω hj₀ hj₁ hL₀ hL₁
    hDisc (fun n ↦ (w n).val) (p v).val hBody' hE'
    (hMass _ _ (oneLevel_complex_values_of_real_body _ _ hBody'))
  have hw : Tendsto w atTop (𝓝 (p v)) := by
    rw [tendsto_subtype_rng,
      (IsInducing.induced (fun w : Strip (D.pairData a b) input output ↦ w.map)).tendsto_nhds_iff]
    exact hMap
  have hq := ((isQuotientMap_stripPoint (D.pairData a b) input output).continuous.tendsto (p v)).comp hw
  have hq' : Tendsto (fun n ↦ Q (moduliPoint D ![a,b] (unaryInputs D a b input) output (u n)))
      atTop (𝓝 (Q (moduliPoint D ![a,b] (unaryInputs D a b input) output v))) := by
    simpa only [Function.comp_def,w,stripPoint_shiftNativeStrip,p,Q,
      stripPoint_unaryConfigurationStrip hData input output d hc₀.isClosed hc₁.isClosed] using hq
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using
    (Q.symm.continuous.tendsto _).comp hq'

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.native_quotient_tendsto_of_oneLevelFullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.native_quotient_tendsto_of_oneLevelFullConverges
