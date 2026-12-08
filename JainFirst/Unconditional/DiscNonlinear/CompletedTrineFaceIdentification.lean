module

public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
public import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.NativeInterface.Data
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Physical residual coefficients at the off-shell trine face

The coefficient maps differentiate and read the actual compact trine tube.
Their geometric centre is permitted to have nonzero Floer residual.
-/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Features" => TrineSpatialFeatures
local notation "dι" => (mfderiv I₃ Iₐ trineSpatialInclusion)

variable {D : StripData trineProductForm}
  (f : C(ChordInterval × ChordInterval, TrineProduct))
  (T : StripProductTransport (trineSpatialIndexedMap f))
  {δ : ℝ} {hEdge : ∀ side s, f (trineSpatialEdge side s) ∈ (trineArcBrane side).support}
  (S : SpatialStripTube I₃ (M := TrineProduct) δ (trineSpatialPlanes f T hEdge))
  (hTube : S.compactTube = trineSpatialCompactTube f T)

local notation "χ" => trineSpatialResidualFeatureMap f T
local notation "F" => trineSpatialResidualAmbient f
local notation "dom" => trineSpatialResidualDomain f

include hTube in
/-- The physical finite formula is the inclusion of the literal spatial tube. -/
theorem completedTrineFaceResidualAmbient_eq_tube (w : Point) (v : Fibre) :
    F (χ w, v) = trineSpatialInclusion (S.tube (w, v)) := by
  have h := trineSpatialResidualAmbient_eq_compactTube f T (stripParameter w.1, chordParameter w.2) v
  simpa only [trineSpatialResidualFeatureMap, ← hTube, S.compactTube_pullback] using h

include hTube in
/-- The finite vertical derivative is the true inclusion differential applied
to the inverse of the actual spatial frame, at any displacement in its ball. -/
theorem completedTrineFaceResidualVertical_eq_tube (w : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius) (v : Fibre) :
    fiberDerivative F (χ w, x) v = dι (S.tube (w, x)) ((S.tube_frame w x hx).symm v) := by
  let q := (stripParameter w.1, chordParameter w.2)
  let U (a : Fibre) := S.tube (w, a)
  have he : (fun a : Fibre ↦ F (χ w, a)) = trineSpatialInclusion ∘ U :=
    funext (completedTrineFaceResidualAmbient_eq_tube f T S hTube w)
  have hS : U = fun a ↦ trineSpatialCompactTube f T (q, a) := by
    funext a
    change S.tube (w, a) = _
    rw [← S.compactTube_pullback, hTube]
  have hD : MDifferentiableAt 𝓘(ℝ, Fibre) I₃ U x := by
    rw [hS]
    exact (contMDiff_trineSpatialCompactTube_fibre f T q).mdifferentiableAt (by simp)
  have h₁ := hasFDerivAt_fiberDerivative F (p := (χ w, x))
    ((contDiff_trineSpatialResidualAmbient f).differentiable (by simp) _)
  change HasFDerivAt (fun a ↦ F (χ w, a)) (fiberDerivative F (χ w, x)) x at h₁
  rw [he] at h₁
  have h₂ := (contMDiff_trineSpatialInclusion.mdifferentiableAt (by simp) (x := U x)).hasMFDerivAt
  have h := DFunLike.congr_fun (h₁.unique (h₂.comp x hD.hasMFDerivAt).hasFDerivAt) v
  change _ = dι (S.tube (w, x)) (mfderiv 𝓘(ℝ, Fibre) I₃ U x v) at h
  rw [← S.tube_frame_symm w x hx v] at h
  exact h

include hTube in
/-- The Gram readout returns the exact native spatial frame on physical tangents. -/
theorem completedTrineFaceResidualRead_eq_tube (w : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius)
    (hq : (χ w, x) ∈ dom) (v : TangentSpace I₃ (S.tube (w, x))) :
    trineSpatialResidualRead f (χ w, x) (dι (S.tube (w, x)) v) = S.tube_frame w x hx v := by
  let e := S.tube_frame w x hx
  have h := completedTrineFaceResidualVertical_eq_tube f T S hTube w x hx (e v)
  change _ = dι (S.tube (w, x)) (e.symm (e v)) at h
  rw [e.symm_apply_apply] at h
  rw [← h]
  exact trineSpatialResidualRead_apply f _ hq _

include hTube in
/-- Differentiating the true finite horizontal features with displacement fixed
is exactly the spatial native horizontal derivative. -/
theorem completedTrineFaceResidualHorizontal_eq_tube
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ ∞ (stripMap f) closedStrip) (w : Point) (hw : w ∈ openStrip)
    (x : Fibre) (hx : x ∈ ball 0 S.radius) (a : Point) :
    trineSpatialResidualHorizontal f (χ w, x) (fderivWithin ℝ χ closedStrip w a) =
      dι (S.tube (w, x)) (mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, x)) w a) := by
  have hC : w ∈ closedStrip := Ioo_subset_Icc_self hw
  have hN := stripClosed_mem_nhds hw
  have hχ := (((contDiffOn_trineSpatialResidualFeatureMap f T hf).differentiableOn
    (by simp)) w hC).differentiableAt hN
  have hF := (contDiff_trineSpatialResidualAmbient f).differentiable (by simp) (χ w, x)
  let k (z : Point) := S.tube (z, x)
  have he : F ∘ (fun z : Point ↦ (χ z, x)) = trineSpatialInclusion ∘ k :=
    funext fun z ↦ completedTrineFaceResidualAmbient_eq_tube f T S hTube z x
  have hk : MDifferentiableAt 𝓘(ℝ, Point) I₃ k w :=
    spatialTube_heldFixed_mdifferentiableAt (I := I₃) (M := TrineProduct) S w hw x hx
  have hi := contMDiff_trineSpatialInclusion.mdifferentiableAt (by simp) (x := k w)
  change fderiv ℝ F (χ w, x) (fderivWithin ℝ χ closedStrip w a, 0) = _
  rw [fderivWithin_of_mem_nhds hN]
  exact physical_horizontal_feature_derivative (I := I₃) (M := TrineProduct) (E := Fibre)
    (Z := Features) (B := Ambient) trineSpatialInclusion k χ F w x hχ hF hk hi he a

include hTube in
private theorem completedTrineFaceResidualComplex_eq_tube (w : Point) (hw : w ∈ closedStrip) (x : Fibre)
    (v : TangentSpace I₃ (S.tube (w, x))) :
    trineSpatialAmbientComplex D ((χ w).1, F (χ w, x)) (dι (S.tube (w, x)) v) =
      dι (S.tube (w, x)) (D.complexStructure.tangentEndomorphism (w.2, S.tube (w, x)) v) := by
  rw [trineSpatialResidualFeatureMap_time f T hw, completedTrineFaceResidualAmbient_eq_tube f T S hTube]
  exact trineSpatialAmbientComplex_inclusion D w.2 _ v

include hTube in
/-- On the full chart ball, the finite principal coefficient is the actual
variable structure in the native spatial frame. -/
theorem completedTrineFaceResidualPrincipal_eq_pair (w : Point) (hw : w ∈ closedStrip) (x : Fibre)
    (hx : x ∈ ball 0 S.radius) (hq : (χ w, x) ∈ dom) :
    trineSpatialResidualPrincipal f D (trineSpatialResidualJetAt f T w, x) =
      S.pairPrincipalInFrame D w x := by
  simp only [SpatialStripTube.pairPrincipalInFrame, dite_eq_left hx]
  apply ContinuousLinearMap.ext
  intro v
  change trineSpatialResidualRead f (χ w, x)
      (trineSpatialAmbientComplex D ((χ w).1, F (χ w, x)) (fiberDerivative F (χ w, x) v)) =
    S.tube_frame w x hx
      (D.complexStructure.tangentEndomorphism (w.2, S.tube (w, x)) ((S.tube_frame w x hx).symm v))
  rw [completedTrineFaceResidualVertical_eq_tube f T S hTube w x hx,
    completedTrineFaceResidualComplex_eq_tube f T S hTube w hw,
    completedTrineFaceResidualRead_eq_tube f T S hTube w x hx hq]

include hTube in
/-- The finite zeroth residual agrees with the actual perturbed native
residual on every displaced point of the open-strip chart. -/
theorem completedTrineFaceResidualZeroth_eq_pair
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ ∞ (stripMap f) closedStrip) (w : Point) (hw : w ∈ openStrip) (x : Fibre)
    (hx : x ∈ ball 0 S.radius) (hq : (χ w, x) ∈ dom) :
    trineSpatialResidualZeroth f D (trineSpatialResidualJetAt f T w, x) =
      S.pairZerothResidualInFrame D w x := by
  simp only [SpatialStripTube.pairZerothResidualInFrame, dite_eq_left hx]
  let y := S.tube (w, x)
  let a : Fibre := mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, x)) w (1, 0)
  let b : Fibre := mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, x)) w (0, 1)
  let c : Fibre := chordVectorField D w.2 y
  let J : Fibre →L[ℝ] Fibre := D.complexStructure.tangentEndomorphism (w.2, y)
  let Lι : Fibre →L[ℝ] Ambient := dι y
  let L := trineSpatialAmbientComplex D ((χ w).1, F (χ w, x))
  have hw' : w ∈ closedStrip := Ioo_subset_Icc_self hw
  change trineSpatialResidualRead f (χ w, x)
    (trineSpatialResidualHorizontal f (χ w, x) (fderivWithin ℝ χ closedStrip w (1, 0)) +
      L (trineSpatialResidualHorizontal f (χ w, x) (fderivWithin ℝ χ closedStrip w (0, 1)) -
        trineSpatialAmbientHamiltonian D ((χ w).1, F (χ w, x)))) =
      S.tube_frame w x hx (a + J (b - c))
  have hX : trineSpatialAmbientHamiltonian D ((χ w).1, F (χ w, x)) = Lι c := by
    rw [trineSpatialResidualFeatureMap_time f T hw', completedTrineFaceResidualAmbient_eq_tube f T S hTube]
    exact trineSpatialAmbientHamiltonian_inclusion D w.2 y
  have hₛ : trineSpatialResidualHorizontal f (χ w, x) (fderivWithin ℝ χ closedStrip w (1, 0)) = Lι a :=
    completedTrineFaceResidualHorizontal_eq_tube f T S hTube hf w hw x hx (1, 0)
  have hₜ : trineSpatialResidualHorizontal f (χ w, x) (fderivWithin ℝ χ closedStrip w (0, 1)) = Lι b :=
    completedTrineFaceResidualHorizontal_eq_tube f T S hTube hf w hw x hx (0, 1)
  have hJ : L (Lι (b - c)) = Lι (J (b - c)) :=
    completedTrineFaceResidualComplex_eq_tube f T S hTube w hw' x (b - c)
  rw [hₛ, hₜ, hX, ← map_sub, hJ, ← map_add]
  exact completedTrineFaceResidualRead_eq_tube f T S hTube w x hx hq _

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.completedTrineFaceResidualPrincipal_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.completedTrineFaceResidualPrincipal_eq_pair

/-- info: 'JainFirst.Pairwise.TrineAmbient.completedTrineFaceResidualZeroth_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.completedTrineFaceResidualZeroth_eq_pair
