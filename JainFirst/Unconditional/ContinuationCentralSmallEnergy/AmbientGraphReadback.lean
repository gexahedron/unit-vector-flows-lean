module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.ConfinedPhysicalGraph
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-! Read the original embedded map directly from the straightened graph
by the exact gauge extended to the full linear ambient. This avoids an
inverse to the embedded submanifold when transferring derivative bounds. -/

@[expose] public noncomputable section

open Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (F → Vec3))

omit [Fintype F] in
/-- Ambient extension of the original tapered fibre gauge. -/
def physicalAmbientReadback (q : R2 × Y) : Y :=
  ((cylindricalTestComplexShear W.C W.H (originalClockExtended forward q.1) q.2.1.1,
    q.2.1.2), q.2.2)

theorem physicalAmbientReadback_smooth :
    ContDiff ℝ ∞ (physicalAmbientReadback (F := F) W forward) := by
  have hC : ContDiff ℝ ∞ (fun q : R2 × Y ↦ originalClockExtended forward q.1) :=
    (originalClockExtended_smooth forward).comp contDiff_fst
  have hP : ContDiff ℝ ∞ (fun q : R2 × Y ↦ q.2.1.1) := contDiff_snd.fst.fst
  have h := (contDiff_cylindricalTestComplexShear W.C W.H).comp (hC.prodMk hP)
  exact (h.prodMk contDiff_snd.fst.snd).prodMk contDiff_snd.snd

theorem physicalAmbientReadback_recover (u : C(ChordInterval × ChordInterval, M))
    {z : R2} (hz : z ∈ closedStrip) :
    physicalAmbientReadback (F := F) W forward
      (Prod.map id (cobordismFixedBoundary_fullAmbientInclusion F)
        (straightenedSourceGraph W forward u z)) =
      cobordismFixedBoundary_fullAmbientInclusion F (stripMap u z) := by
  have hi : ⇑(cobordismFixedBoundary_fullAmbientInclusion F) =
      Prod.map (Prod.map id (Prod.map ((↑) : UnitSphere → Vec3) ((↑) : UnitSphere → Vec3)))
        (sphereProductInclusion F) := by
    funext x
    simp [cobordismFixedBoundary_fullAmbientInclusion, cobordismFixedBoundary_sphereInclusion,
      cobordismFixedBoundary_sphereProductInclusion, Prod.map]
  have h := congrArg (cobordismFixedBoundary_fullAmbientInclusion F)
    (congrArg Prod.snd (physicalGraphGauge_recover W forward u hz))
  rw [hi] at h ⊢
  exact h

section Derivative

variable {V X Z : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The original derivative read back from a graph through one smooth
ambient map has one bound on the fixed compact confinement. -/
theorem exists_uniform_embedding_readback_derivative {f : X → Z}
    (hf : ContDiff ℝ 1 f) {K : Set X} (hK : IsCompact K) :
    ∃ B ≥ 0, ∀ (g : V → X) (s : Set V) (x : V), g x ∈ K → UniqueDiffWithinAt ℝ s x →
      DifferentiableWithinAt ℝ g s x →
      ‖fderivWithin ℝ (f ∘ g) s x‖ ≤ B * ‖fderivWithin ℝ g s x‖ := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hf.continuous_fderiv (by decide)).continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro g s x hx hs hg
  have hc := hf.differentiable (by simp) (g x)
  rw [fderivWithin_comp x hc.differentiableWithinAt hg (mapsTo_univ _ _) hs, fderivWithin_univ]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right ((hB _ hx).trans (le_max_left _ _)) (norm_nonneg _))

end Derivative

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.physicalAmbientReadback_recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.physicalAmbientReadback_recover
