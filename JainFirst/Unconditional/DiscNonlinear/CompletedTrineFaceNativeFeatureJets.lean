module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceControlledActualTransport
public import JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Pairwise.TrineSpatialResidualDomain
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-! Bound all actual scaled trine features from the very same rotation
field. The raw physical position derivative is not an extra assumption:
the certified rotation sends the fixed original physical midpoint to the
literal preglue, so its raw jet is a fixed matrix evaluation. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => ℝ × ℝ
local notation "V" => (Fin 3 → ℝ)
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z" => (ℝ × (Fin 3 → M))
local notation "G" => TrineSpatialFeatures
local notation "m" => (stripTransportMidpoint,stripTransportMidpoint)
local notation "S" => Floer.closedStrip

def nativeMidpointMulVec (u : V) : M →L[ℝ] V :=
  (show M →ₗ[ℝ] V from {
    toFun := fun R ↦ R *ᵥ u
    map_add' := fun A B ↦ Matrix.add_mulVec A B u
    map_smul' := fun a A ↦ Matrix.smul_mulVec a A u }).toContinuousLinearMap

/-- A fixed midpoint gives one linear readout of the time and rotation
parameters into all the literal physical residual features. -/
def nativeTrineFeatureReadout (x : TrineProduct) : Z →L[ℝ] G :=
  let L : (Fin 3 → M) →L[ℝ] (Fin 3 → V) := ContinuousLinearMap.pi fun i ↦
    (nativeMidpointMulVec (ofLp (TrineReindex.toPi x i : Vec3))).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ M) i)
  (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → M)).prod
    ((L.prod (ContinuousLinearMap.id ℝ (Fin 3 → M))).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → M)))

private theorem nativeTrineFeatureReadout_eq
    (x : TrineProduct) (f : C(Square,TrineProduct)) (hf : f m = x)
    (T : StripProductTransport (trineSpatialIndexedMap f))
    (p : Point) (hp : p ∈ S) :
    trineSpatialResidualFeatureMap f T p =
      nativeTrineFeatureReadout x (p.2, T.matrixMap (stripParameter p.1,chordParameter p.2)) := by
  let q : Square := (stripParameter p.1,chordParameter p.2)
  have ht : (chordParameter p.2 : ℝ) = p.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hp)
  change ((chordParameter p.2 : ℝ), ((fun i ↦ ofLp (trineSpatialIndexedMap f q i : Vec3)), T.matrixMap q)) =
    nativeTrineFeatureReadout x (p.2,T.matrixMap q)
  apply Prod.ext ht
  change ((fun i : Fin 3 ↦ ofLp (trineSpatialIndexedMap f q i : Vec3)), T.matrixMap q) =
    ((fun i : Fin 3 ↦ (T.coords i).matrix q *ᵥ ofLp (TrineReindex.toPi x i : Vec3)), T.matrixMap q)
  refine Prod.ext (funext fun i ↦ ?_) rfl
  have h := (T.coords i).transport q
  change (T.coords i).matrix q *ᵥ ofLp (trineSpatialIndexedMap f m i : Vec3) =
    ofLp (trineSpatialIndexedMap f q i : Vec3) at h
  have hb : trineSpatialIndexedMap f m = TrineReindex.toPi x :=
    (trineSpatialIndexedMap_apply f m).trans (congrArg TrineReindex.toPi hf)
  rw [hb] at h
  exact h.symm

/-- A uniform control of the actual rotation jets implies uniform control
of every physically used trine background jet in the same source frame.
The constants are chosen before the actual native strip and its scale;
this uses only the literal midpoint and exact transported fields. -/
theorem nativeTrineFeature_scaled_fderivWithin_le
    (x : TrineProduct) (f : C(Square,TrineProduct)) (hf : f m = x)
    (T : StripProductTransport (trineSpatialIndexedMap f))
    (p : Point) (hp : p ∈ S) (w C : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hMat : ∀ i : Fin 3, w * ‖fderivWithin ℝ
      (fun z : Point ↦ (T.coords i).matrix (stripParameter z.1,chordParameter z.2)) S p‖ ≤ C) :
    w * ‖fderivWithin ℝ (trineSpatialResidualFeatureMap f T) S p‖ ≤
      ‖nativeTrineFeatureReadout x‖ * max 1 C := by
  let R (i : Fin 3) (z : Point) := (T.coords i).matrix (stripParameter z.1,chordParameter z.2)
  let DS := ContinuousLinearMap.snd ℝ ℝ ℝ
  let J := ContinuousLinearMap.pi (fun i ↦ fderivWithin ℝ (R i) S p)
  let B (z : Point) : Z := (z.2, fun i ↦ R i z)
  let L := nativeTrineFeatureReadout x
  have hRi (i : Fin 3) : HasFDerivWithinAt (R i) (fderivWithin ℝ (R i) S p) S p :=
    (((T.coords i).smooth.differentiableOn (by simp)) p hp).hasFDerivWithinAt
  have hB : HasFDerivWithinAt B (DS.prod J) S p :=
    DS.hasFDerivAt.hasFDerivWithinAt.prodMk (hasFDerivWithinAt_pi.2 hRi)
  have hLD := (L.hasFDerivAt.comp_hasFDerivWithinAt _ hB).fderivWithin
    (uniqueDiffOn_closedStrip p hp)
  have hEq : EqOn (trineSpatialResidualFeatureMap f T) (L ∘ B) S :=
    fun z hz ↦ nativeTrineFeatureReadout_eq x f hf T z hz
  have hJ : ‖w • (DS.prod J)‖ ≤ max 1 C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _))
    intro v
    change ‖(w • (DS v),fun i ↦ w • (fderivWithin ℝ (R i) S p v))‖ ≤ _
    rw [Prod.norm_def, norm_smul, Real.norm_of_nonneg hw0]
    apply max_le
    · have hS : ‖DS v‖ ≤ 1 * ‖v‖ :=
        DS.le_of_opNorm_le (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) v
      calc
        w * ‖DS v‖ ≤ ‖DS v‖ := mul_le_of_le_one_left (norm_nonneg _) hw1
        _ ≤ max 1 C * ‖v‖ := hS.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      rw [norm_smul, Real.norm_of_nonneg hw0]
      calc
        w * ‖fderivWithin ℝ (R i) S p v‖ ≤
            w * (‖fderivWithin ℝ (R i) S p‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hw0
        _ = (w * ‖fderivWithin ℝ (R i) S p‖) * ‖v‖ := by ring
        _ ≤ max 1 C * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((hMat i).trans (le_max_right _ _)) (norm_nonneg _)
  rw [fderivWithin_congr' hEq hp, hLD]
  have hLin : w • (L.comp (DS.prod J)) = L.comp (w • (DS.prod J)) := by
    apply ContinuousLinearMap.ext
    intro v
    change w • L ((DS.prod J) v) = L (w • ((DS.prod J) v))
    exact (L.map_smul w ((DS.prod J) v)).symm
  rw [← Real.norm_of_nonneg hw0, ← norm_smul, hLin]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hJ (norm_nonneg _))

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.nativeTrineFeature_scaled_fderivWithin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.nativeTrineFeature_scaled_fderivWithin_le
