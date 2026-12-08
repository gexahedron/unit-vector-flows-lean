module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
public import JainFirst.Pairwise.TrineSpatialResidualIdentification
public import JainFirst.Pairwise.TrineSpatialSectionBoundaryAxes
public import JainFirst.Pairwise.TrineHeightGluingComponents
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The unchanged completed trine displacement is smooth on each physical
exterior region, where the selected splice is literally an aligned original
component tube. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

local notation "Point" => ℝ × ℝ
local notation "S" => Floer.closedStrip
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => Fin 3 → Vec3
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "ι" => trineSpatialInclusion
local notation "dι" => (mfderiv I₃ 𝓘(ℝ, Ambient) ι)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {i o : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D i o) (U : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ} (L : TrineSpatialGluingComponent u U δ)
  {planes : Bool → ℝ → Submodule ℝ Fibre}
  (T : SpatialStripTube I₃ (M := TrineProduct) δ planes)
  {b : StripW1p δ planes 4} (hb : b ∈ T.region)
  (a : ℝ) (e : Fibre ≃L[ℝ] Fibre)

local notation "ξ" => (T.fullBoundedValue b : Point → Fibre)

include hb in
/-- A literal translated component formula provides smooth readback of the
original coordinate, up to the transverse edges, for any region on which
the selected spliced tube has this exact formula. No small-coordinate
replacement or new radius is used. -/
theorem trine_exterior_original_displacement_smooth
    (hMap : ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap (T.map b)) S)
    {K : Set Point} (hKS : K ⊆ S)
    (hLiteral : ∀ z ∈ K, ∀ x : Fibre, T.tube (z,x) = L.tube.tube (z+(a,0),e x)) :
    ContDiffOn ℝ ∞ ξ K := by
  let χ (z : Point) := trineSpatialResidualFeatureMap u.map U (z+(a,0))
  let F (p : TrineSpatialFeatures × Fibre) := trineSpatialResidualAmbient u.map (p.1,e p.2)
  let y : Point → Ambient := ι ∘ stripMap (T.map b)
  have hχ : ContDiffOn ℝ ∞ χ K := by
    apply (contDiffOn_trineSpatialResidualFeatureMap u.map U u.smooth).comp
      (contDiff_id.add contDiff_const).contDiffOn
    intro p hp
    change (p+(a,0)).2 ∈ Icc (0 : ℝ) 1
    have hp₀ := hKS hp
    change p.2 ∈ Icc (0 : ℝ) 1 at hp₀
    simpa only [Prod.snd_add,add_zero] using hp₀
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_trineSpatialResidualAmbient u.map).comp
      (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))
  have hEq (z : Point) (hz : z ∈ K) (x : Fibre) : F (χ z,x) = ι (T.tube (z,x)) := by
    rw [hLiteral z hz x]
    exact trineSpatialResidualAmbient_eq_tube u U L.tube L.tube_literal (z+(a,0)) (e x)
  have hy : ContDiffOn ℝ ∞ y K :=
    (contMDiffOn_iff_contDiffOn.mp (contMDiff_trineSpatialInclusion.comp_contMDiffOn hMap)).mono hKS
  have hRead : EqOn y (fun z ↦ F (χ z,ξ z)) K := by
    intro z hz
    change y z = F (χ z,ξ z)
    rw [hEq z hz]
    exact congrArg ι (T.stripMap_eq_tube_fullBoundedValue hb (hKS hz))
  intro z hz
  have hBall : ξ z ∈ ball 0 T.radius := by
    have h := hb
    rw [T.region_eq_fullBoundedValue_preimage] at h
    exact mem_ball_zero_iff.2 ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans_lt
      (mem_ball_zero_iff.1 h))
  let f (x : Fibre) := T.tube (z,x)
  have hf : MDifferentiableAt 𝓘(ℝ,Fibre) I₃ f (ξ z) := by
    have hs : ContMDiffOn 𝓘(ℝ,Fibre) I₃ ∞ f (ball 0 T.radius) :=
      T.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        (fun _ hx ↦ ⟨hKS hz,hx⟩)
    exact ((hs _ hBall).contMDiffAt (isOpen_ball.mem_nhds hBall)).mdifferentiableAt (by simp)
  let J := fiberDerivative F (χ z,ξ z)
  have hJ : ∀ v : Fibre, J v = dι (f (ξ z)) ((T.tube_frame z (ξ z) hBall).symm v) := by
    have h₁ := hasFDerivAt_fiberDerivative F (p := (χ z,ξ z)) (hF.differentiable (by simp) _)
    have h₂ := (contMDiff_trineSpatialInclusion.mdifferentiableAt (by simp)
      (x := f (ξ z))).hasMFDerivAt.comp (ξ z) hf.hasMFDerivAt
    have he : (fun v : Fibre ↦ F (χ z,v)) = ι ∘ f := funext (hEq z hz)
    rw [he] at h₁
    have heq := h₁.unique h₂.hasFDerivAt
    intro v
    calc
      J v = dι (f (ξ z)) (mfderiv 𝓘(ℝ,Fibre) I₃ f (ξ z) v) :=
        DFunLike.congr_fun heq v
      _ = _ := congrArg (fun w : TangentSpace I₃ (f (ξ z)) ↦
        (show Ambient from dι (f (ξ z)) w)) (T.tube_frame_symm z (ξ z) hBall v).symm
  have hInj : Injective J := by
    intro v w h
    apply (T.tube_frame z (ξ z) hBall).symm.injective
    apply trineSpatialInclusion_derivative_injective (f (ξ z))
    simpa only [hJ] using h
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective J.toLinearMap
    (LinearMap.ker_eq_bot.mpr hInj)
  exact contDiffWithinAt_of_parametricImage hF hz (hχ z hz)
    (T.fullBoundedValue b).continuous.continuousWithinAt (hy z hz) hRead
    r.toContinuousLinearMap (by
      intro v
      change r (J v) = v
      exact DFunLike.congr_fun hr v)

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trine_exterior_original_displacement_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trine_exterior_original_displacement_smooth
