module

public import JainFirst.NativeInterface.V2.Gluing
public import JainFirst.Unconditional.Gluing.NativeConvergenceTail
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.CollarLengthTopological
import JainFirst.Unconditional.BrokenCollarFullConvergence.Neck

/-! The one-manifold consumer reads the same accepted native class-fibre
collar in its reciprocal neck coordinate. No change of convergence,
face building, chart, or class is made. -/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.Extraction
open JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Unconditional.BrokenCollarFullConvergence

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 140000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a,DiscClass (L a) → ℤ} {n : ℕ} {X : Fin (n+1) → O}
  {x : ∀ i : Fin n,D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))} {B : NativeInterface.RelativeClass L}
  (F : FaceBuildings D J μ) (f : FacesOfClass D J μ X x z B)

local notation "P" => D.OneDimensionalPolygons X x z B
local notation "b" => F.toFull n X x z B (Sum.inr f)

/-- The same accepted chart, reparametrized by its reciprocal, meets both
directions of the original one-manifold gluing criterion at the exact F-face. -/
theorem gluingAtFace_of_exact_native_classFibre_end
    (hEnd : NativeInterface.EndGluingAcceptance (oneDimConverges D J X x z B)
      (fun u ↦ D.moduliClass X x z u.val.val) (FullBuilding.class D J) b) :
    GluingAtFace F f := by
  obtain ⟨ε,U,hε,_,hEnter,e,_,hCrit⟩ := hEnd
  let R₀ : ℝ := 1 / ε
  have hR₀ : 0 < R₀ := one_div_pos.2 hε
  have hrad : 1 / R₀ = ε := one_div_one_div ε
  let hConv := fun seq : ℕ → P ↦ nativeConv F X x z B seq (Sum.inr f)
  have hChart : ∃ chart : Ioo (0 : ℝ) (1 / R₀) ≃ₜ U,
      ∀ a : ℕ → Ioo (0 : ℝ) (1 / R₀),
        Tendsto (fun m ↦ (a m).val) atTop (𝓝 0) ↔ hConv (fun m ↦ (chart (a m)).val) := by
    rw [hrad]
    exact ⟨e,hCrit⟩
  obtain ⟨chart,hChartCrit⟩ := hChart
  have hε' : 0 < 1 / R₀ := one_div_pos.2 hR₀
  let a₀ : Ioo (0 : ℝ) (1 / R₀) :=
    ⟨(1 / R₀) / 2,half_pos hε',half_lt_self hε'⟩
  obtain ⟨glue,_,hCont,hInj,hForward,hCoverage⟩ :=
    collar_length_convergence_and_coverage chart (reciprocalNeckHomeomorph hR₀)
      a₀ hConv (fun _ _ h hu ↦ nativeConv_congr F h hu) hEnter hChartCrit
      (tendsto_reciprocalNeck hR₀) (by
        intro rs hr
        simpa only [reciprocalNeckHomeomorph_symm_apply,one_div,Function.comp_def] using
          (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 (0 : ℝ))).comp hr)
  exact gluingAtFace_of_convergence_and_coverage F f R₀ hR₀ glue hCont hInj hForward hCoverage

/-- The native Sobolev and uniform first-jet acceptance includes the
original one-dimensional gluing at the same specific face. -/
theorem gluingAtFace_of_nativeEndGluingAcceptance
    {branes : O → BraneData I M} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ gap : ℝ}
    (h : NativeEndGluingAcceptance D J X x z B branes p δ gap b) : GluingAtFace F f :=
  gluingAtFace_of_exact_native_classFibre_end F f h.1

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.gluingAtFace_of_exact_native_classFibre_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.gluingAtFace_of_exact_native_classFibre_end

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.gluingAtFace_of_nativeEndGluingAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.gluingAtFace_of_nativeEndGluingAcceptance
