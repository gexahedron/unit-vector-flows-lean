module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphGauge
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The total derivative of the tapered diffeomorphism has identity
horizontal block, and its vertical block is the actual fibre derivative. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Idom" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

theorem physicalGraphGauge_mfderiv_first (p : R2 × M) (v : TangentSpace Ig p) :
    (mfderiv Ig Ig (physicalGraphGauge W forward) p v).1 = v.1 := by
  let G := physicalGraphGauge (F := F) W forward
  have h := mfderiv_comp_apply p
    (mdifferentiableAt_fst : MDifferentiableAt Ig Idom Prod.fst (G p))
    (G.contMDiff.mdifferentiableAt (by simp)) v
  have he : Prod.fst ∘ G = (Prod.fst : R2 × M → R2) := funext (physicalGraphGauge_first W forward)
  rw [he, mfderiv_fst, mfderiv_fst] at h
  exact h.symm

theorem physicalGraphGauge_mfderiv_vertical (p : R2 × M) (v : TangentSpace I p.2) :
    mfderiv Ig Ig (physicalGraphGauge W forward) p (0, v) =
      (0, mfderiv I I (planarGaugeMotion W (originalClockExtended forward p.1)) p.2 v) := by
  let G := physicalGraphGauge (F := F) W forward
  let κ : M → R2 × M := fun y ↦ (p.1, y)
  have hκ : MDifferentiableAt I Ig κ p.2 := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hκ' : mfderiv I Ig κ p.2 v = (0, v) := by
    change mfderiv I Ig (fun y : M ↦ (p.1, id y)) p.2 v = _
    rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,
      mfderiv_const, mfderiv_id]
    rfl
  have h := mfderiv_comp_apply p.2 (G.contMDiff.mdifferentiableAt (by simp)) hκ v
  rw [hκ'] at h
  have hm : MDifferentiableAt I I (planarGaugeMotion W (originalClockExtended forward p.1)) p.2 :=
    (planarGaugeDiffeomorph (D := F) W (originalClockExtended forward p.1)).contMDiff.mdifferentiableAt
      (by simp)
  have he : G ∘ κ = fun y : M ↦ (p.1, planarGaugeMotion W (originalClockExtended forward p.1) y) :=
    rfl
  rw [he, mfderiv_prodMk mdifferentiableAt_const hm, mfderiv_const] at h
  exact h.symm

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.physicalGraphGauge_mfderiv_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.physicalGraphGauge_mfderiv_vertical
