module

public import JainFirst.Floer.RoundTrineDiscMarkedModel
import all JainFirst.Floer.RoundTrineDiscMarkedModel
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoWeakChart
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
import all JainFirst.PaperFaithful.Pearl2.DiscParametricWeakEquation
import all JainFirst.DiscLinearizationTrine

/-!
# Local return from the fixed-round first-mark readout

Specialize the verified normalized weak inverse to constant round
structure and the identity first-mark parameter. Its uniqueness is
expressed on the actual curved boundary-map carrier, independently
of which boundary chart presents the maps.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 2600000

local notation "V" => TrineComplexCoordinates
local notation "R" => TrineSplitPlane
local notation "K" => closedBall (0 : ℂ) 1

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Fixed first-mark affine readout of an actual curved boundary state. -/
def roundTrineWeakFirstRead (hq : 2 < q) (i : Fin 3)
    (u : boundaryMapSet hq (triangleChartLagrangian i)) : R :=
  markedBoundaryReadout i ((roundTrineWeakBoundaryValue hq i u).val - triangleDiscCoordinates i 1)

theorem continuous_roundTrineWeakFirstRead (hq : 2 < q) (i : Fin 3) :
    Continuous (roundTrineWeakFirstRead hq i) :=
  (markedBoundaryReadout i).continuous.comp
    ((continuous_subtype_val.comp (continuous_roundTrineWeakBoundaryValue hq i)).sub continuous_const)

private theorem roundTrineZeroCorrection_dbar (hq : 2 < q) (a : R) (u : DiscW1p V q) :
    parametricDiscDbar hq (fun _ : R × V ↦ 0) continuous_const (a, u) = dbarL u := by
  apply Lp.ext
  filter_upwards [parametricDiscDbar_ae hq (fun _ : R × V ↦ 0) continuous_const (a, u),
    (conjWirtingerPartL (E := V)).coeFn_compLpL (derivativeL u)] with z hz h
  change _ = (conjWirtingerPartL.compLpL q discMeasure (derivativeL u)) z
  rw [hz, h, zero_apply, add_zero]

private theorem roundTrineWeak_centre_zero_raw (hq : 2 < q) (i : Fin 3)
    (u : boundaryMapSet hq (triangleChartLagrangian i))
    (hU : markedCentreContact i (representativeL hq u.val ⟨0, by simp⟩) = 0) :
    (rawTrineReadout hq (triangleFactorRotation i) (u.val - (triangleBoundaryDisc hq i).val)).2 = 0 := by
  let z : K := ⟨0, by simp⟩
  let δ := u.val - (triangleBoundaryDisc hq i).val
  have hz : representativeL hq (triangleBoundaryDisc hq i).val z = 0 := by
    change representativeL hq (triangleDiscSobolev i) z = _
    rw [representativeL_triangleDiscSobolev]
    simp [triangleDiscCoordinates, z]
  have hrep : representativeL hq δ z = representativeL hq u.val z := by
    dsimp only [δ]
    rw [map_sub]
    change representativeL hq u.val z - representativeL hq (triangleBoundaryDisc hq i).val z = _
    rw [hz, sub_zero]
  let c := markedCentreContact i (representativeL hq δ z)
  have hc : c = 0 := by
    change markedCentreContact i (representativeL hq δ z) = 0
    rw [hrep]
    exact hU
  change (-c.im, c.re) = 0
  rw [hc]
  simp

/-- On a genuine nearby region of curved boundary maps, a weak round
zero with exact centre contact is uniquely determined by its actual
first-mark readout. Its local return is continuous in the graph norm. -/
theorem exists_roundTrineDiscWeakFixedReturn (hq : 2 < q) (i : Fin 3) :
    ∃ (solve : R → boundaryMapSet hq (triangleChartLagrangian i))
      (U : Set (boundaryMapSet hq (triangleChartLagrangian i))) (A : Set R),
      IsOpen U ∧ triangleBoundaryDisc hq i ∈ U ∧ IsOpen A ∧ (0 : R) ∈ A ∧
      solve 0 = triangleBoundaryDisc hq i ∧ ContinuousOn solve A ∧
      ∀ a ∈ A, ∀ u ∈ U, dbarL u.val = 0 →
        markedCentreContact i (representativeL hq u.val ⟨0, by simp⟩) = 0 →
        roundTrineWeakFirstRead hq i u = a → solve a = u := by
  let : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  let Z : TrineWeakCorrection R := fun _ ↦ 0
  have hZ : ContDiff ℝ 1 Z := contDiff_const
  obtain ⟨e, y, he₀, he, hy₀, hyC, hEvt, hUniq⟩ :=
    exists_normalizedTrineWeak_branch hq i Z hZ (fun _ ↦ rfl) id contDiffAt_id rfl
  obtain ⟨A₀, X₀, hAo, hA₀, hXo, hX₀, hprod⟩ := mem_nhds_prod_iff'.1 hUniq
  obtain ⟨W, hW, hWC⟩ := hyC.contDiffOn (le_rfl : (1 : ℕ∞ω) ≤ 1) (by simp)
  have hE : {a | y a ∈ e.source} ∈ 𝓝 (0 : R) := hEvt.mono (fun _ h ↦ h.1)
  obtain ⟨Q, hQ, hQo, hQ₀⟩ := _root_.mem_nhds_iff.1 (inter_mem hW hE)
  let A := A₀ ∩ Q
  let U := e.target ∩ e.symm ⁻¹' X₀
  let solve := e ∘ y
  have heT : triangleBoundaryDisc hq i ∈ e.target := he ▸ e.map_source he₀
  have hei : e.symm (triangleBoundaryDisc hq i) = 0 := he ▸ e.left_inv he₀
  refine ⟨solve, U, A, e.isOpen_inter_preimage_symm hXo, ⟨heT, ?_⟩, hAo.inter hQo,
    ⟨hA₀, hQ₀⟩, ?_, ?_, ?_⟩
  · change e.symm (triangleBoundaryDisc hq i) ∈ X₀
    rw [hei]
    exact hX₀
  · change e (y 0) = _
    rwa [hy₀]
  · exact e.continuousOn.comp (hWC.continuousOn.mono (fun _ h ↦ (hQ h.2).1))
      (fun _ h ↦ (hQ h.2).2)
  · intro a ha u hu huD huC hur
    let x := e.symm u
    have hex : e x = u := e.right_inv hu.1
    have H := hprod (show (a, x) ∈ A₀ ×ˢ X₀ from ⟨ha.1, hu.2⟩)
    have hD₀ : (normalizedTrineWeakEquation hq i e Z hZ.continuous (a, x)).1 = 0 := by
      change parametricDiscDbar hq (fun _ : R × V ↦ 0) continuous_const (a, (e x).val) = 0
      rw [roundTrineZeroCorrection_dbar, hex]
      exact huD
    have hR : (normalizedTrineWeakEquation hq i e Z hZ.continuous (a, x)).2.1 = a := by
      have h := normalizedTrineWeakEquation_first_readout hq i e he Z hZ.continuous (a, x)
      change _ = markedBoundaryReadout i
        (representativeL hq (e x).val (circleInclusion 1) - triangleDiscCoordinates i 1) at h
      rw [hex] at h
      exact h.trans (show markedBoundaryReadout i
        (representativeL hq u.val (circleInclusion 1) - triangleDiscCoordinates i 1) = a from hur)
    have hC₀ : (normalizedTrineWeakEquation hq i e Z hZ.continuous (a, x)).2.2 = 0 := by
      change (rawTrineReadout hq (triangleFactorRotation i) ((e x).val - (e 0).val)).2 = _
      rw [hex, he]
      exact roundTrineWeak_centre_zero_raw hq i u huC
    have hSol : y a = x := H.1 (Prod.ext hD₀ (Prod.ext hR hC₀))
    exact (congrArg e hSol).trans hex

end JainFirst.PaperFaithful.Pearl2
