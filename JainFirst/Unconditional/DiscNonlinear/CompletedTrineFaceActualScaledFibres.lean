module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMeasuredScaledFiniteEquation
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceScaledFiniteCoefficientControl
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceSameTransportScaledNativeFeaturesBound

/-! Common scaling bounds on the actual measured coefficients of the
same selected local-S matrix family. No tube or transport is reselected. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeDiscFacePreglue Pairwise.TrineAmbient JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "E₃" => TrineArcFibre
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z" => TrineSpatialFeatures
local notation "m" => (stripTransportMidpoint,stripTransportMidpoint)

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
  {maslov : DiscClass (sideBrane globalTrine globalEquators upper) → ℤ}

theorem exists_same_transport_trine_uniform_scaled_fibre_lipschitz
    (hεL : 0 < εL) (hπ : εL < Real.pi) (b : Fibre F a x upper maslov)
    (P : Fin 3 → ℝ × ℂ → M₃)
    (hP : ∀ i, ContDiffOn ℝ ∞ (P i) (Icc (0:ℝ) 1 ×ˢ closedDisc))
    (f₀ : C(Sq,TrineProduct)) (h₀ : f₀ m = x.val chordStart)
    {K U : Set Z} {r : ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hr : 0 < r)
    (hDom : U ×ˢ ball (0 : E₃) r ⊆ trineSpatialResidualDomain f₀) :
    ∃ L ≥ (0:ℝ), ∀ (node : ℝ) {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∀ (T : StripProductTransport (trineSpatialIndexedMap (preglue b node hε))),
        (∀ i, EqOn (fun z : Point ↦ (T.coords i).matrix (stripParameter z.1,chordParameter z.2))
          (fun z : Point ↦ P i (z.2,discCoordinate upper node ε z)) closedStrip) →
        range (trineSpatialFeatures (preglue b node hε) T) ⊆ K →
        ∀ z ∈ closedStrip, ∀ u v : E₃, u ∈ ball 0 (r/2) → v ∈ ball 0 (r/2) →
          ‖scaledTrineFacePrincipal (preglue b node hε) (F.data a)
              (scaled_trine_native_feature T upper node ε z,u) -
            scaledTrineFacePrincipal (preglue b node hε) (F.data a)
              (scaled_trine_native_feature T upper node ε z,v)‖ ≤ L*‖u-v‖ ∧
          ‖fiberHadamardFactor (scaledTrineFaceZeroth (preglue b node hε) (F.data a))
              (scaled_trine_native_feature T upper node ε z,u) -
            fiberHadamardFactor (scaledTrineFaceZeroth (preglue b node hε) (F.data a))
              (scaled_trine_native_feature T upper node ε z,v)‖ ≤ L*‖u-v‖ := by
  obtain ⟨A,_,hA⟩ := exists_same_transport_trine_scaled_native_features_bound hεL hπ b P hP
  obtain ⟨L,hL,hLip⟩ :=
    exists_scaledTrineFace_fibre_lipschitz_of_midpoint (A := A) (F.data a) f₀ hK hU hKU hr hDom
  refine ⟨L,hL,?_⟩
  intro node ε hε hε1 T hRead hRange z hz u v hu hv
  let f := preglue b node hε
  let w := faceSourceFactor upper node ε z
  let D := fderivWithin ℝ (trineSpatialResidualFeatureMap f T) closedStrip z
  have hw : w ∈ Icc (0:ℝ) 1 := ⟨(faceSourceFactor_pos upper node hε z).le,
    (faceSourceFactor_bounds upper node hε z).2⟩
  have hD : w*‖D‖ ≤ A := hA node hε hε1 T hRead z hz
  have hSlot (p : Point) (hp : ‖p‖ = 1) : ‖w • D p‖ ≤ A := by
    rw [norm_smul,Real.norm_of_nonneg hw.1]
    exact (mul_le_mul_of_nonneg_left (D.le_opNorm p) hw.1).trans (by rwa [hp,mul_one])
  have hm : f m = f₀ m := (preglue_spatial_midpoint_eq_original_chord hεL hπ b node hε).trans h₀.symm
  have hCmp : trineSpatialResidualFeatureMap f T z ∈ K :=
    hRange (mem_range_self (stripParameter z.1,chordParameter z.2))
  exact hLip f hm w (trineSpatialResidualFeatureMap f T z) (w • D (1,0)) (w • D (0,1)) hw hCmp
    (hSlot (1,0) (by norm_num [Prod.norm_def])) (hSlot (0,1) (by norm_num [Prod.norm_def]))
    u v hu hv

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_same_transport_trine_uniform_scaled_fibre_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_same_transport_trine_uniform_scaled_fibre_lipschitz
