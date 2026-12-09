module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceNativeFeatureJets
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceControlledInsertionMatrix
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalBounds
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceFixedMidpoint

/-! The chosen physical rotation field in the shared native row bounds
the actual finite first feature jets in conformal coordinates. The
transport is supplied with its literal original matrix readback; there
is no second choice of T. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeDiscFacePreglue Pairwise.TrineAmbient
open JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "Point" => (ℝ × ℝ)
local notation "CS" => Floer.closedStrip
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
  {maslov : DiscClass (sideBrane globalTrine globalEquators upper) → ℤ}

/-- One bound for all actual native scaled feature derivative slots of
every row of the specified original matrix family. The given T must
read precisely that matrix family on the physical strip; it is not
replaced by an existential bounded substitute. -/
theorem exists_same_transport_trine_scaled_native_features_bound
    (hεL : 0 < εL) (hπ : εL < Real.pi) (b : Fibre F a x upper maslov)
    (P : Fin 3 → ℝ × ℂ → M₃)
    (hP : ∀ i, ContDiffOn ℝ ∞ (P i) (Icc (0:ℝ) 1 ×ˢ closedDisc)) :
    ∃ C ≥ (0 : ℝ), ∀ (node : ℝ) {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∀ (T : StripProductTransport (trineSpatialIndexedMap (preglue b node hε))),
        (∀ i, EqOn (fun z : Point ↦ (T.coords i).matrix (stripParameter z.1,chordParameter z.2))
          (fun z : Point ↦ P i (z.2,discCoordinate upper node ε z)) CS) →
        ∀ z ∈ CS, faceSourceFactor upper node ε z * ‖fderivWithin ℝ
          (trineSpatialResidualFeatureMap (preglue b node hε) T) CS z‖ ≤ C := by
  classical
  let w (side : Bool) (node ε : ℝ) (z : Point) : ℝ :=
    if 0 < ε then faceSourceFactor side node ε z else 0
  have hwn : ∀ side node ε z, 0 ≤ w side node ε z := by
    intro side node ε z
    dsimp only [w]
    split_ifs with hε
    · exact (faceSourceFactor_pos side node hε z).le
    · exact le_rfl
  have hwu : ∀ side node ε z, w side node ε z ≤ 1 := by
    intro side node ε z
    dsimp only [w]
    split_ifs with hε
    · exact (faceSourceFactor_bounds side node hε z).2
    · norm_num
  obtain ⟨B,hB,hβ⟩ := exists_scaleFactor_mul_fderiv_le
  have hβ' : ∀ side node ε, 0 < ε → ε ≤ 1 → ∀ z ∈ CS,
      w side node ε z * ‖fderiv ℝ (discCoordinate side node ε) z‖ ≤ B := by
    intro side node ε hε hε1 z hz
    simpa only [w, ite_eq_left hε, faceSourceFactor] using hβ side node ε hε hε1 z hz
  choose C hC hb using fun i : Fin 3 ↦ exists_uniform_actual_insert_matrix_derivative
    (P i) (hP i) w hwn hwu hB hβ'
  let M := ∑ i, C i
  refine ⟨‖nativeTrineFeatureReadout (x.val chordStart)‖ * max 1 M, by positivity, ?_⟩
  intro node ε hε hε1 T hRead z hz
  have hMat (i : Fin 3) : faceSourceFactor upper node ε z *
      ‖fderivWithin ℝ (fun q : Point ↦ (T.coords i).matrix
        (stripParameter q.1,chordParameter q.2)) CS z‖ ≤ M := by
    rw [fderivWithin_congr (hRead i) (hRead i hz)]
    have hi := (hb i upper node ε hε hε1 z hz).trans
      (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ i))
    simpa only [w, ite_eq_left hε] using hi
  exact nativeTrineFeature_scaled_fderivWithin_le
    (x.val chordStart) (preglue b node hε)
    (preglue_spatial_midpoint_eq_original_chord hεL hπ b node hε) T z hz
    (faceSourceFactor upper node ε z) M (faceSourceFactor_pos upper node hε z).le
    (faceSourceFactor_bounds upper node hε z).2 hMat

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_same_transport_trine_scaled_native_features_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_same_transport_trine_scaled_native_features_bound
