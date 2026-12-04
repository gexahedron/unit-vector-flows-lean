module

public import JainFirst.Floer.NativeStripC0SmoothStage
public import JainFirst.Floer.NativeStripSelectedProfiles
public import JainFirst.Floer.CompactStripShift
import all JainFirst.StripBubble2Native
import all JainFirst.StripCompactnessRescaling

/-!
# The same selected ordinary-stage profiles converge smoothly

A retained native profile with empty concentration already carries value
convergence of its original translated sequence. The actual graph-stage
geometry upgrades that convergence to every physical spatial derivative.
The selected subsequence, centers, profile strip, full ends and original
Hamiltonian datum are used exactly as supplied.

The statements below apply directly to `ActualStageSelectedProfile`, whose
underlying type is the native selected profile used here. They neither
select a replacement profile nor assert that its concentration is empty.
The real-coordinate result reads back the literal translations of the
original compactified maps.
-/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open JainFirst.Pairwise JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "formS" => sphereProductForm D
local notation "sympS" => sphereProductForm_isSymplectic D
local notation "inclS" => sphereProductInclusion D

include φ

/-- The retained bubble-free profile of an actual ordinary stage has
all-order physical complex-chart convergence on the same translated
sequence. No additional subsequence or selected limit is introduced. -/
theorem nativeStageSelectedProfile_smooth_complex_convergence
    {P : StripData formS} {s : Finset E}
    {input output : HamiltonianChord P G.vertexConstraint (edgeStage s)}
    {u : ℕ → Strip P input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : NativeSelectedStripProfile sympS inclS u c χ)
    (hZ : p.concentration = ∅) :
    ∀ x : D → UnitSphere, ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k
        (extChartAt Iₛ x ∘ ((u n).longitudinalShift (c n)).complexMap) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt Iₛ x ∘ p.strip.complexMap) complexStrip)
      atTop (complexStrip ∩ p.strip.complexMap ⁻¹' (extChartAt Iₛ x).source) := by
  apply nativeStageStrip_smooth_complex_convergence_of_locallyUniformly G φ
    (fun n ↦ (u n).longitudinalShift (c n)) p.strip
  simpa only [hZ, Finset.coe_empty, sdiff_empty] using p.convergence

/-- Every real physical derivative of the original translated maps
converges on each compact chart window to the retained ordinary-stage
profile. The original subsequence and centers are unchanged. -/
theorem nativeStageSelectedProfile_smooth_convergence
    {P : StripData formS} {s : Finset E}
    {input output : HamiltonianChord P G.vertexConstraint (edgeStage s)}
    {u : ℕ → Strip P input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : NativeSelectedStripProfile sympS inclS u c χ)
    (hZ : p.concentration = ∅) :
    ∀ x (K : Set (ℝ × ℝ)), IsCompact K →
      K ⊆ closedStrip ∩ (stripMap p.strip.map) ⁻¹' (extChartAt Iₛ x).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (fun z : ℝ × ℝ ↦ extChartAt Iₛ x (stripMap (u n).map (z.1 + c n, z.2)))
          closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt Iₛ x ∘ stripMap p.strip.map) closedStrip)
        atTop K := by
  have hC : TendstoLocallyUniformlyOn
      (fun n ↦ ((u n).longitudinalShift (c n)).complexMap)
      p.strip.complexMap atTop complexStrip := by
    simpa only [hZ, Finset.coe_empty, sdiff_empty] using p.convergence
  let a := Complex.equivRealProdCLM.symm
  have hMaps : MapsTo a closedStrip complexStrip := by
    intro z hz
    simpa only [complexStrip, mem_ofPred_eq, a,
      Complex.equivRealProdCLM_symm_apply_im] using hz
  have hReal := hC.comp a hMaps a.continuous.continuousOn
  have hPhysical : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap ((u n).longitudinalShift (c n)).map)
      (stripMap p.strip.map) atTop closedStrip := by
    simpa only [Strip.complexMap, Function.comp_def, a,
      ContinuousLinearEquiv.apply_symm_apply] using hReal
  intro x K hK hSub k
  have h := nativeStageStrip_smooth_convergence_of_locallyUniformly G φ
    (fun n ↦ (u n).longitudinalShift (c n)) p.strip hPhysical x K hK hSub k
  simpa only [Function.comp_def, Strip.longitudinalShift_map,
    stripMap_compactStripShift] using h

end JainFirst.Floer.V4
