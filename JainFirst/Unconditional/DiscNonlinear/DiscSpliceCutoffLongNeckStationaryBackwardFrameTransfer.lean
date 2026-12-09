module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOldStripBackwardAmbientVariation
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import JainFirst.Floer.HamiltonianStationaryStripCore
public import JainFirst.Native.NativeDiscFacePreglueMap
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! A chart-local lemma for the literal backward transfer of a supplied
stationary-centred spatial strip tube. It selects no tube, reference
frame, or weight. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

variable {D : Type} [Fintype D]
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "dι" => (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D))

/-- The actual tube's backward derivative, read in the given fixed
reference frame, is smooth through both edges of the closed rectangle.
The only centre equality is the map-zero field of this same tube. -/
theorem contDiffOn_stationaryCentred_backwardFrameTransfer
    (A : StripData (sphereProductForm D)) {δ : ℝ}
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (T : SpatialStripTube Iₛ (M := D → UnitSphere) δ planes)
    {B₀ B₁ : Set (D → UnitSphere)} (x : HamiltonianChord A B₀ B₁)
    (hZero : T.map 0 = chordStationaryMap A x)
    (e : Fibre →L[ℝ] Fibre) (side : Bool) (node : ℝ) :
    ContDiffOn ℝ ∞
      (fun p : Point ↦ e.comp
        ((mfderiv Iₛ Iₛ (chordFlow A p.2 (sideTime side))
          (stripMap (T.map 0) p)).comp ((T.frame 0 p).symm).toContinuousLinearMap))
      (Icc (node - 1) (node + 1) ×ˢ Icc (0 : ℝ) 1) := by
  let K : Set Point := Icc (node - 1) (node + 1) ×ˢ Icc (0 : ℝ) 1
  let y : D → UnitSphere := x.val (sideEndpoint side)
  let N : Ambient →L[ℝ] Fibre :=
    mfderiv 𝓘(ℝ, Ambient) Iₛ (sphereProductNormalize D) (sphereProductInclusion D y)
  let L : Ambient →L[ℝ] Fibre := e.comp N
  let B (p : Point) : Fibre →L[ℝ] Ambient := oldStripBackwardAmbient A T (sideTime side) p
  let hNondegenerate := (sphereProductForm_isSymplectic D).isNondegenerate
  have hCentre (p : Point) (hp : p ∈ Floer.closedStrip) :
      chordFlow A p.2 (sideTime side) (stripMap (T.map 0) p) = y := by
    let t : ChordInterval := ⟨p.2, hp⟩
    have ht : chordParameter p.2 = t := Set.projIcc_of_mem _ hp
    have hOld : stripMap (T.map 0) p = x.val t := by
      calc
        _ = stripMap (chordStationaryMap A x) p := congrArg (fun u ↦ stripMap u p) hZero
        _ = x.val (chordParameter p.2) := rfl
        _ = x.val t := congrArg x.val ht
    calc
      _ = chordFlow A p.2 (sideTime side) (x.val t) := by rw [hOld]
      _ = chordFlow A p.2 (sideTime side) (chordFlow A (sideTime side) p.2 y) :=
        congrArg (chordFlow A p.2 (sideTime side)) (chordFlow_from_side A hNondegenerate x side t).symm
      _ = y := (chordFlow_trans A hNondegenerate (sideTime side) p.2 (sideTime side) y).trans
        (chordFlow_self A (sideTime side) y)
  have hB : ContDiffOn ℝ ∞ B K :=
    (exists_oldStripBackwardAmbient_lipschitz A T node (sideTime side)).1
  have hL : ContDiffOn ℝ ∞ (fun _ : Point ↦ L) K := contDiffOn_const
  refine (hL.clm_comp hB).congr (fun p hp ↦ ?_)
  apply ContinuousLinearMap.ext
  intro v
  let a : Fibre :=
    (mfderiv Iₛ Iₛ (chordFlow A p.2 (sideTime side)) (stripMap (T.map 0) p))
      (((T.frame 0 p).symm) v)
  have hN : N (dι y a) = a := sphereProductNormalize_mfderiv_inclusion D y a
  change e a = e (N (dι (chordFlow A p.2 (sideTime side) (stripMap (T.map 0) p)) a))
  exact (congrArg e hN.symm).trans
    (congrArg (fun w : D → UnitSphere ↦ e (N (dι w a))) (hCentre p hp.2).symm)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.contDiffOn_stationaryCentred_backwardFrameTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.contDiffOn_stationaryCentred_backwardFrameTransfer
