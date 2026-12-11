module

public import JainFirst.Unconditional.DiscPhysicalNormalization.ActualClockTangents
public import JainFirst.Native.NativeDiscFacePreglueClock
public import JainFirst.Unconditional.DiscResidual.Pointwise
public import JainFirst.HamiltonianBubbleTransport

/-!
# Physical rank of the two original disc clocks

At an immersed point of the same original marked disc, dimensionless
node and logarithmic-scale changes have independent physical velocities.
The original Hamiltonian flow and ambient inclusion preserve that rank.
Changing back to the literal node and scale multiplies the two domain
coordinates by the same nonzero scale.  The actual native frame then
preserves the physical rank by the reconstruction theorem.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Analysis Floer Floer.V4 _root_.JainFirst.Pairwise
  _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2
open NativeDiscFacePreglue DiscNonlinear DiscNonlinear.TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ClockPoint" => ((ℝ × ℝ) × Point)
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "dι" => (mfderiv I₃ 𝓘(ℝ, Ambient) trineSpatialInclusion)

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b)

private theorem hasFDerivAt_original_clock_parameters (node ε : ℝ) :
    HasFDerivAt (fun u : ℝ × ℝ ↦ (node + ε * u.1, ε * Real.exp u.2))
      (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hNode : HasFDerivAt (fun u : ℝ × ℝ ↦ node + ε * u.1) (ε • X) 0 := by
    simpa only [X, ContinuousLinearMap.coe_fst', Pi.smul_def, smul_eq_mul] using
      (X.hasFDerivAt.const_smul ε).const_add node
  have hExp : HasFDerivAt (fun u : ℝ × ℝ ↦ Real.exp u.2) Y 0 := by
    simpa only [Real.exp_zero, one_smul, Y, ContinuousLinearMap.coe_snd',
      Function.comp_def] using
      (Real.hasDerivAt_exp 0).comp_hasFDerivAt_of_eq (0 : ℝ × ℝ)
        Y.hasFDerivAt (by simp [Y])
  have hScale : HasFDerivAt (fun u : ℝ × ℝ ↦ ε * Real.exp u.2) (ε • Y) 0 := by
    simpa only [Pi.smul_def, smul_eq_mul] using hExp.const_smul ε
  have hColumns : (ε • X).prod (ε • Y) = ε • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    apply ContinuousLinearMap.ext
    intro u
    rfl
  simpa only [hColumns] using hNode.prodMk hScale

/-- At an immersed original-disc point in the unchanged insertion core,
the actual physical node/scale differential is injective. -/
theorem discClockAmbientOperator_injective_at_regular_core
    (hεL : 0 < εL) (hπ : εL < Real.pi) (node ε : ℝ) (hε : 0 < ε)
    (q : ℂ) (hq : 0 < q.im) (hcore : ‖(ε : ℂ) * q‖ < 1 / 8)
    (hRank : Injective (mfderiv 𝓘(ℝ, ℂ) I₃ (fibreDisc b).disc
      ((fibreDisc b).mark * standardCayley q))) :
    Injective (discClockAmbientOperator R
      ((node, ε), rescaledPoint side node ε q)) := by
  let p := rescaledPoint side node ε q
  let d := fibreDisc b
  let κ (u : ℝ × ℝ) : ℝ × ℝ := (node + ε * u.1, ε * Real.exp u.2)
  let K : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ε • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  let g (u : ℝ × ℝ) : ℂ :=
    (d.mark : ℂ) * discCoordinate side (κ u).1 (κ u).2 p
  let B : (ℝ × ℝ) →L[ℝ] ℂ := (d.mark : ℂ) • discClockSlopes side q
  have hp : p ∈ Floer.openStrip :=
    rescaledPoint_mem_openStrip_of_clockCore side node hε q hq hcore
  have hnear : ‖sideCoordinate side node p‖ < 1 / 4 := by
    rw [sideCoordinate_rescaledPoint]
    linarith
  have hg : HasFDerivAt g B 0 := by
    simpa only [g, B, κ, p, Pi.smul_def, smul_eq_mul] using
      (hasFDerivAt_discCoordinate_rescaledPoint_clock side node hε q hq hcore).const_smul
        (d.mark : ℂ)
  have hg0 : g 0 = (d.mark : ℂ) * standardCayley q := by
    simp only [g, κ, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
      Real.exp_zero, mul_one]
    rw [discCoordinate_rescaled_core side node hε q hcore.le]
  have hDiscPoint : g 0 ∈ openDisc := by
    simpa only [g, κ, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
      Real.exp_zero, mul_one, DiscResidual.insertionPoint] using
      DiscResidual.insertionPoint_mem_openDisc d node hε hp hnear
  have hDisc : MDifferentiableAt 𝓘(ℝ, ℂ) I₃ d.disc (g 0) :=
    (d.disc.smooth.contMDiffAt
      (mem_of_superset (isOpen_ball.mem_nhds hDiscPoint) ball_subset_closedBall)).mdifferentiableAt
      (by simp)
  have hRank' : Injective (mfderiv 𝓘(ℝ, ℂ) I₃ d.disc (g 0)) := by
    rw [hg0]
    exact hRank
  have hm : (d.mark : ℂ) ≠ 0 := by
    intro hm
    have hn := DiscResidual.norm_mark d
    rw [hm, norm_zero] at hn
    exact zero_ne_one hn
  have hB : Injective B := by
    intro u v huv
    apply discClockSlopes_injective side hq
    apply mul_left_cancel₀ hm
    exact huv
  let φ := chordFlowDiffeomorph (F.data aL) isSymplectic_trineProductForm (sideTime side) p.2
  let L : (ℝ × ℝ) →L[ℝ] Ambient :=
    (dι (φ (d.disc (g 0)))).comp
      ((mfderiv I₃ I₃ φ (d.disc (g 0))).comp
        ((mfderiv 𝓘(ℝ, ℂ) I₃ d.disc (g 0)).comp B))
  have hL : Injective L :=
    (trineSpatialInclusion_derivative_injective _).comp
      ((φ.isInvertible_mfderiv (x := d.disc (g 0)) (by simp)).injective.comp
        (hRank'.comp hB))
  have hFlow : MDifferentiableAt I₃ I₃ φ (d.disc (g 0)) :=
    φ.contMDiff.mdifferentiableAt (by simp)
  have hInclusion : MDifferentiableAt I₃ 𝓘(ℝ, Ambient) trineSpatialInclusion
      (φ (d.disc (g 0))) :=
    contMDiff_trineSpatialInclusion.mdifferentiableAt (by simp)
  have hGeom : HasFDerivAt
      (fun u : ℝ × ℝ ↦ trineSpatialInclusion (φ (d.disc (g u)))) L 0 := by
    simpa only [L, Function.comp_def] using
      (hInclusion.hasMFDerivAt.comp (0 : ℝ × ℝ)
        (hFlow.hasMFDerivAt.comp (0 : ℝ × ℝ)
          (hDisc.hasMFDerivAt.comp (0 : ℝ × ℝ) hg.hasMFDerivAt))).hasFDerivAt
  have hEq : (fun u : ℝ × ℝ ↦ discClockAmbientCentre R (κ u, p)) =
      (fun u : ℝ × ℝ ↦ trineSpatialInclusion (φ (d.disc (g u)))) := by
    funext u
    have hPos : 0 < (κ u).2 := mul_pos hε (Real.exp_pos _)
    rw [discClockAmbientCentre_eq_actual R hεL hπ (κ u).1 (κ u).2 hPos p
      (Ioo_subset_Icc_self hp)]
    change trineSpatialInclusion
        (stripMap (fibrePreglue isSymplectic_trineProductForm.isNondegenerate b (κ u).1 hPos) p) = _
    rw [fibrePreglue_stripMap isSymplectic_trineProductForm.isNondegenerate b
      (κ u).1 hPos (Ioo_subset_Icc_self hp)]
    rfl
  rw [← hEq] at hGeom
  have hBase : ((node, ε), p) ∈ discClockDomain := ⟨⟨mem_univ _, hε⟩, hp⟩
  have hCentre : HasFDerivAt (fun a : ℝ × ℝ ↦ discClockAmbientCentre R (a, p))
      (discClockAmbientOperator R ((node, ε), p)) (κ 0) := by
    simpa only [discClockAmbientOperator, κ, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
      Real.exp_zero, mul_one] using discClockAmbientCentre_hasFDerivAt_parameters R hBase
  have hParameters : HasFDerivAt κ K 0 := hasFDerivAt_original_clock_parameters node ε
  have hSame : (discClockAmbientOperator R ((node, ε), p)).comp K = L :=
    (hCentre.comp (0 : ℝ × ℝ) hParameters).unique hGeom
  have hCombined : Injective ((discClockAmbientOperator R ((node, ε), p)).comp K) := by
    rw [hSame]
    exact hL
  have hK : Surjective K := by
    intro u
    refine ⟨ε⁻¹ • u, ?_⟩
    simp only [K, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  intro u v huv
  obtain ⟨u₀, rfl⟩ := hK u
  obtain ⟨v₀, rfl⟩ := hK v
  exact congrArg K (hCombined huv)

/-- The two physical clocks retain their rank in the same original
native fibre at every such regular core point. -/
theorem discClockOperator_injective_at_regular_core
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (node ε : ℝ) (hε : 0 < ε)
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes)
    (hTube : S.compactTube = trineSpatialCompactTube (TrineFace.preglue b node hε)
      (R.transport node ε hε))
    (hεL : 0 < εL) (hπ : εL < Real.pi) (q : ℂ) (hq : 0 < q.im)
    (hcore : ‖(ε : ℂ) * q‖ < 1 / 8)
    (hRank : Injective (mfderiv 𝓘(ℝ, ℂ) I₃ (fibreDisc b).disc
      ((fibreDisc b).mark * standardCayley q))) :
    Injective (discClockOperator R ((node, ε), rescaledPoint side node ε q)) :=
  discClockOperator_injective_of_ambient R node ε hε S hTube hεL hπ
    (rescaledPoint side node ε q)
    (rescaledPoint_mem_openStrip_of_clockCore side node hε q hq hcore)
    (discClockAmbientOperator_injective_at_regular_core R hεL hπ node ε hε q hq hcore hRank)

end JainFirst.Unconditional.DiscPhysicalNormalization
