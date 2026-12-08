module

public import JainFirst.Unconditional.ContinuationActualIndex.FrozenShearEnd
public import JainFirst.Unconditional.ContinuationActualIndex.ExactEndGaugeInverse

/-! The exact complementary shear transports the signed inverses on
the actual frozen coefficient without replacing the original weight. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis Native.Slice.Block
open ContinuousLinearMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2700000

local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]

local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "Planes" => (Bool → ℝ → Submodule ℝ Fibre)
local notation "edge" b => (ite (b = true) (1 : ℝ) 0)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)


local notation "Jet" => Fibre × Fibre × Fibre
local notation "Symbol" => Jet →L[ℝ] Fibre
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- At one literal frozen end, the retained positive and negative spectral
tests agree before and after removal of the actual frame connection.
This does not impose a new signed transversality cutoff. -/
theorem selectedFrozenShearSignedInvertible_iff
    (P : Bool → Submodule ℝ Fibre) (gain : ℝ)
    (Jp Jn Zp : ℝ → Endo)
    (hInter : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v,
      Jp t (continuationIndexFibreShear (D := D) (t*gain) v) =
        continuationIndexFibreShear (D := D) (t*gain) (Jn t v))
    (hCancel : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v,
      Jp t (deriv (fun w ↦ continuationIndexFibreShear (D := D) (w*gain)) t v) +
        Zp t (continuationIndexFibreShear (t*gain) v) = 0)
    (Mp Mn : Lp Symbol ∞ ν)
    (hp : ∀ᵐ z ∂ν, ∀ x : Jet, Mp z x = x.2.1 + Jp z.2 x.2.2 + Zp z.2 x.1)
    (hn : ∀ᵐ z ∂ν, ∀ x : Jet, Mn z x = x.2.1 + Jn z.2 x.2.2)
    (a : ℝ) :
    let Pr : Planes := fun b _ ↦ P b
    let Q : Planes := fun b _ ↦ (P b).comap
      (continuationIndexFibreShear (D := D) ((edge b)*gain)).toLinearMap
    (stripJetOperator 0 Pr 4 (stripDirectionalSymbol Mp a)).IsInvertible ↔
      (stripJetOperator 0 Q 4 (stripDirectionalSymbol Mn a)).IsInvertible := by
  let Pr : Planes := fun b _ ↦ P b
  let Q : Planes := fun b _ ↦ (P b).comap
    (continuationIndexFibreShear (D := D) ((edge b)*gain)).toLinearMap
  obtain ⟨A,B,hA,_,hBA,hAB,hDef⟩ := exists_selectedFrozenShearEndFibreMaps P gain Jp Zp hCancel
  have hJ : ∀ᵐ z ∂ν, ∀ x, Jp z.2 (A.toFun z x) = A.toFun z (Jn z.2 x) := by
    filter_upwards [Floer.openStrip_ae] with z hz x
    rw [hA]
    exact hInter z.2 hz x
  have hN : ∀ᵐ z ∂ν, ∀ x : Jet, Mn z x =
      x.2.1 + (Jn ∘ Prod.snd) z x.2.2 + (0 : Point → Endo) z x.1 := by
    simpa only [Pi.zero_apply,zero_apply,add_zero,Function.comp_apply] using hn
  exact (JainFirst.Unconditional.ContinuationActualIndex.signedEndOperatorInvertible_iff_of_exactFibreGauge
    Q Pr A B (Eventually.of_forall hBA) (Eventually.of_forall hAB)
    (Jn ∘ Prod.snd) (Jp ∘ Prod.snd) 0 (Zp ∘ Prod.snd) Mn Mp hN hp hJ hDef a).symm

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedFrozenShearSignedInvertible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedFrozenShearSignedInvertible_iff
