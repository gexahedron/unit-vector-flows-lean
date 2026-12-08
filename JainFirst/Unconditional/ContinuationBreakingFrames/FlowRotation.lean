module

public import JainFirst.Unconditional.ContinuationBreakingFrames.BreakingSplice
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import JainFirst.Floer.V4.PairExistence.PairEndpointAdapter
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations

/-!
# Rotation flows of chord-flow coordinates (roadmap R4, flow layer)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`).

The chord-flow coordinates `C` of the preglue lane are chosen by `Classical.choice`; only their
field `C.hamiltonian_flow : HamiltonianFlow P C.flow` is known. Here:

* `hamiltonianFlow_eq_chordFlow`: on the strip width EVERY smooth Hamiltonian flow of `P` (sphere
  product, product form) is the literal Hamiltonian time map `chordFlow P 0` (uniqueness of the
  time-dependent integral curves, TauCeti `timeDependentFlowOf_eq_of_hasMFDerivAt`);
* `chordRotationFlowOfHeight`: if the Hamiltonian vector field of `P` is that of a height sum
  `sphereProductHeight a`, the flow of `C` is the product of the round rotations
  `exp (t • so(a d))`, a `ChordRotationFlow` (smooth rotation field);
* `chordRotationFlowOfZero`: if the Hamiltonian of `P` vanishes the flow of `C` is the identity on
  the strip width (`HamiltonianFlow.eq_id_of_zero`), the constant rotation field `1`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix NormedSpace Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {D : Type} [Fintype D]

/-- **Uniqueness of the Hamiltonian flow on the strip width.** Every smooth Hamiltonian flow of
`P` (in the sense of `NativeInterface.V2.HamiltonianFlow`) is the literal time map
`chordFlow P 0` at every time `t ∈ [0, 1]`. -/
theorem hamiltonianFlow_eq_chordFlow (P : StripData (sphereProductForm D))
    {φ : ℝ → (D → UnitSphere) → D → UnitSphere}
    (h : NativeInterface.V2.HamiltonianFlow P φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : D → UnitSphere) : φ t x = chordFlow P 0 t x := by
  have hω := (sphereProductForm_isSymplectic D).isNondegenerate
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod (sphereProductModel D)) (sphereProductModel D).tangent 1
      (fun p : ℝ × (D → UnitSphere) ↦
        (⟨p.2, chordVectorField P p.1 p.2⟩ : TangentBundle (sphereProductModel D) (D → UnitSphere))) :=
    (chordVectorField_smooth P hω).of_le (by simp)
  have hγs : ContMDiff 𝓘(ℝ) (sphereProductModel D) ∞ (fun r ↦ φ r x) :=
    h.1.comp (contMDiff_id.prodMk contMDiff_const)
  have hγ : ∀ u ∈ Ioo (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) (sphereProductModel D) (fun r ↦ φ r x) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (chordVectorField P u (φ u x))) := by
    intro u hu
    have hd := (hγs.mdifferentiable (by simp) u).hasMFDerivAt
    have he := h.2.2 u (Ioo_subset_Icc_self hu) x
    have hEq : mfderiv 𝓘(ℝ) (sphereProductModel D) (fun r ↦ φ r x) u =
        (1 : ℝ →L[ℝ] ℝ).smulRight (chordVectorField P u (φ u x)) := by
      refine ContinuousLinearMap.ext_ring ?_
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
      exact he
    rw [hEq] at hd
    exact hd
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hint : ∀ t' ∈ Ioo (0 : ℝ) 1, chordFlow P (1 / 2) t' (φ (1 / 2) x) = φ t' x :=
    fun t' ht' ↦ timeDependentFlowOf_eq_of_hasMFDerivAt hX hγ hmid ht'
  have hc1 : Continuous (fun t' ↦ chordFlow P (1 / 2) t' (φ (1 / 2) x)) :=
    ((chordFlow_contMDiff P hω).comp
      ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).continuous
  have hall : ∀ t' ∈ Icc (0 : ℝ) 1, chordFlow P (1 / 2) t' (φ (1 / 2) x) = φ t' x := by
    have hclosed := (isClosed_eq hc1 hγs.continuous).closure_subset_iff.mpr hint
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hclosed
    exact fun t' ht' ↦ hclosed ht'
  have h0 := hall 0 (by simp)
  rw [h.2.1 x] at h0
  have hhalf : φ (1 / 2) x = chordFlow P 0 (1 / 2) x := by
    calc φ (1 / 2) x = chordFlow P (1 / 2) (1 / 2) (φ (1 / 2) x) := (chordFlow_self P _ _).symm
      _ = chordFlow P 0 (1 / 2) (chordFlow P (1 / 2) 0 (φ (1 / 2) x)) :=
          (chordFlow_trans P hω _ _ _ _).symm
      _ = chordFlow P 0 (1 / 2) x := by rw [h0]
  calc φ t x = chordFlow P (1 / 2) t (φ (1 / 2) x) := (hall t ht).symm
    _ = chordFlow P (1 / 2) t (chordFlow P 0 (1 / 2) x) := by rw [hhalf]
    _ = chordFlow P 0 t x := chordFlow_trans P hω _ _ _ _

/-- The one-parameter group of a matrix is smooth. -/
theorem contDiff_exp_smul (A : M₃) : ContDiff ℝ ∞ (fun t : ℝ ↦ exp (t • A)) := by
  have hexp : ContDiff ℝ ∞ (exp : M₃ → M₃) :=
    contDiff_iff_contDiffAt.2 fun x ↦ (exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact hexp.comp (contDiff_id.smul contDiff_const)

/-- The round height rotations are smooth in time. -/
theorem contDiff_sphereHeightRotation (a : Vec3) :
    ContDiff ℝ ∞ (fun t ↦ (sphereHeightRotation a t : M₃)) := by
  have h := contDiff_exp_smul (soThreeEquiv ℝ (ofLp a) : M₃)
  convert h using 1
  funext t
  rfl

/-- The round rotation field of a family of height directions. -/
def heightRotationFamily (a : D → Vec3) : RotationFamily D where
  rot d t := (sphereHeightRotation (a d) t : M₃)
  mem d t := (sphereHeightRotation (a d) t).property
  smooth d := contDiff_sphereHeightRotation (a d)

/-- **Rotation flow of a height Hamiltonian.** If the Hamiltonian vector field of `P` is that of
the height sum `sphereProductHeight a` (at every time), the flow of ANY chord-flow coordinates of
`P` is the product of the round rotations `exp (t • so(a d))` on the strip width. -/
def chordRotationFlowOfHeight {P : StripData (sphereProductForm D)} {L₀ L₁ : Set (D → UnitSphere)}
    {γ : C(ChordInterval, D → UnitSphere)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ChordFlowCoordinates P L₀ L₁ γ V) (a : D → Vec3)
    (hB : chordVectorField P =
      fun _ ↦ (sphereProductForm D).hamiltonianVectorField (sphereProductHeight a)) :
    ChordRotationFlow C where
  toRotationFamily := heightRotationFamily a
  flow_eq t ht p d := by
    rw [hamiltonianFlow_eq_chordFlow P C.hamiltonian_flow ht p,
      chordFlow_eq_productRotation_of_height P a hB 0 t, sub_zero]
    exact TiltedTorus.sphereRotation_coordinates _ _

/-- **Rotation flow of the zero Hamiltonian.** If the Hamiltonian of `P` vanishes, the flow of ANY
chord-flow coordinates of `P` is the identity on the strip width. -/
def chordRotationFlowOfZero {P : StripData (sphereProductForm D)} {L₀ L₁ : Set (D → UnitSphere)}
    {γ : C(ChordInterval, D → UnitSphere)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ChordFlowCoordinates P L₀ L₁ γ V) (hH : ∀ t x, P.hamiltonian (t, x) = 0) :
    ChordRotationFlow C where
  rot _ _ := 1
  mem _ _ := Submonoid.one_mem _
  smooth _ := contDiff_const
  flow_eq t ht p d := by
    rw [C.hamiltonian_flow.eq_id_of_zero P hH ht p, Matrix.one_mulVec]

end JainFirst.Unconditional.ContinuationBreakingFrames
