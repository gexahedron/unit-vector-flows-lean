module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBounds
public import JainFirst.Unconditional.ContinuationActualIndex.NormalizedProjection
public import JainFirst.Pairwise.TrineSpatialSectionPlateauBounds
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound

/-! The bounded end gauges transport both traces of the actual strip. Their product rule acts on the full completed Sobolev domain. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open Floer Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "edge" b => (ite (b = true) (1 : ℝ) 0)

open JainFirst.Native.Slice.Block (stripOpen_ae memLp_top_stripFibreJetField_of_bound)

/-- Pull the two trace planes back by the actual interpolating field. -/
def traces (g : Bool → ℝ → V ≃L[ℝ] V) (P : Planes) : Planes :=
  fun i s ↦ (P i s).comap (map g (s,edge i)).toLinearMap

/-- The two end traces use the full transverse time at their respective sides. -/
def ends (g : Bool → ℝ → V ≃L[ℝ] V) (Q : Bool → Bool → Submodule ℝ V) :
    Bool → Bool → Submodule ℝ V :=
  fun d i ↦ (Q d i).comap (g d (edge i)).toLinearMap

theorem on_tails (g : Bool → ℝ → V ≃L[ℝ] V)
    (hzero : ∀ d, g d 0 = ContinuousLinearEquiv.refl ℝ V) (d : Bool) :
    ∀ᶠ s in tail d, ∀ t, gauge g (s,t) = g d t := by
  cases d
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    exact gauge_of_nonpos g hzero s hs
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact gauge_of_one_le g hzero s hs

private def transport (P Q : Planes) (A : Point → Endo)
    (ha : ContDiffOn ℝ ∞ A closedStrip) (M : ℝ)
    (hM : ∀ z ∈ openStrip, ‖A z‖ + ‖fderiv ℝ A z‖ ≤ M)
    (hP : ∀ s, MapsTo (A (s,0)) (P false s) (Q false s) ∧
      MapsTo (A (s,1)) (P true s) (Q true s)) : StripFibreMap P Q where
  toFun := A
  smooth := ha
  jetBound := memLp_top_stripFibreJetField_of_bound A
    ((ha.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)) M hM
  valueBound := by
    have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
    have hs : openStrip ⊆ closedStrip := fun _ h ↦ Ioo_subset_Icc_self h
    apply memLp_top_of_bound ((ha.continuousOn.mono hs).aestronglyMeasurable ho.measurableSet) M
    filter_upwards [stripOpen_ae] with z hz
    exact (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ A z))).trans (hM z hz)
  mapsPlanes := hP

/-- Exact, mutually inverse maps between the original and the normalized traces. -/
theorem exists_stripMaps [CompleteSpace V] (g : Bool → ℝ → V ≃L[ℝ] V)
    (hg : ∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).toContinuousLinearMap) Width)
    (hi : ∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).symm.toContinuousLinearMap) Width)
    (P : Planes) :
    ∃ (A : StripFibreMap (traces g P) P) (B : StripFibreMap P (traces g P)),
      A.toFun = map g ∧ B.toFun = invMap g ∧
      (∀ z x, B.toFun z (A.toFun z x) = x) ∧ ∀ z x, A.toFun z (B.toFun z x) = x := by
  obtain ⟨M,_,hM⟩ := exists_map_firstDerivative_bound g hg
  obtain ⟨N,_,hN⟩ := exists_invMap_firstDerivative_bound g hi
  have hb (s : ℝ) (i : Bool) :
      MapsTo (invMap g (s,edge i)) (P i s) (traces g P i s) := by
    intro x hx
    change map g (s,edge i) (invMap g (s,edge i) x) ∈ P i s
    rwa [map_invMap]
  exact ⟨transport _ _ (map g) (map_contDiffOn g hg) M hM
      (fun _ ↦ ⟨fun _ h ↦ h, fun _ h ↦ h⟩),
    transport _ _ (invMap g) (invMap_contDiffOn g hi) N hN
      (fun s ↦ ⟨hb s false,hb s true⟩),rfl,rfl,invMap_map g,map_invMap g⟩

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
