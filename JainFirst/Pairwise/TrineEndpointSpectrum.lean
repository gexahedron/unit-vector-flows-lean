module

public import JainFirst.Pairwise.TrineEndpointFlow
public import JainFirst.Native.StripAnalysis.CompactChordGap
public import JainFirst.NativeInterface.Sobolev
import Mathlib.MeasureTheory.Measure.OpenPos
import all JainFirst.Pairwise.TrineEndpointFlow
import all JainFirst.GluingSpliceSpectral
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Uniform weighted gaps at the actual trine chord ends

The native Hamiltonian linearization has the actual time-one flow as its
propagator. The proved nondegeneracy and an affine continuity formula
therefore give one positive end gap throughout every compact interpolation
of Hamiltonians and complex structures. In particular this applies to the
actual product-round structure and the first-sphere height Hamiltonian.

These are coercivity and no-small-eigenvalue statements on chord paths.
They do not assert a bounded inverse for a completed two-dimensional strip
operator or the full ordinary Fredholm–Maslov formula.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual endpoint tangent plane, expressed in the fixed native fibre
using the derivative of the simultaneous trine chart. -/
def trineEndpointPlane (other input side : Bool) : Submodule ℝ TrineArcFibre :=
  (trineArcCoordinatePlane side).map (trineEndpointDerivative other input).toLinearMap

/-- Membership in this submodule is exactly the actual embedded brane tangent
condition, with no supplied plane-identification hypothesis. -/
theorem mem_trineEndpointPlane_iff (other input side : Bool) (v : TrineArcFibre) :
    v ∈ trineEndpointPlane other input side ↔
      (trineArcBrane side).TangentAt (globalArcEndPoint other input) v := by
  obtain ⟨w, rfl⟩ := (trineEndpointDerivative other input).surjective v
  rw [trineEndpointDerivative_mem_tangentAt]
  constructor
  · rintro ⟨z, hz, he⟩
    have heq : z = w := (trineEndpointDerivative other input).injective he
    exact heq ▸ hz
  · intro hw
    exact ⟨w, hw, rfl⟩

/-- The actual native linearization is affine in the interpolation parameter.
This equality supplies operator-norm continuity of the native coefficients. -/
theorem trineEndpointNativeLinearization_affine (other input : Bool) (ε θ : ℝ) :
    trineEndpointNativeLinearization other input ε θ =
      (1 - θ) • trineEndpointNativeLinearization other input ε 0 +
        θ • trineEndpointNativeLinearization other input ε 1 := by
  let A : Space ≃L[ℝ] TrineArcFibre := trineEndpointDerivative other input
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := A.surjective v
  let κ := -ε * Real.cos (endAngle false input)
  have he (r : ℝ) : trineEndpointNativeLinearization other input ε r (A w) =
      A (TrineHeightInterpolation.linearField κ r w) :=
    trineEndpointNativeLinearization_conjugacy other input ε r w
  simp only [add_apply, smul_apply, he]
  have hmodel : TrineHeightInterpolation.linearField κ θ w =
      (1 - θ) • TrineHeightInterpolation.linearField κ 0 w +
        θ • TrineHeightInterpolation.linearField κ 1 w := by
    ext <;> simp [TrineHeightInterpolation.linearField] <;> ring
  simpa only [map_add, map_smul] using congrArg A hmodel

/-- Continuity is established for the actual preferred-chart Hamiltonian
linearization, rather than only for the auxiliary quadratic matrix. -/
theorem continuous_trineEndpointNativeLinearization (other input : Bool) (ε : ℝ) :
    Continuous (trineEndpointNativeLinearization other input ε) := by
  have h : Continuous (fun θ : ℝ ↦
      (1 - θ) • trineEndpointNativeLinearization other input ε 0 +
        θ • trineEndpointNativeLinearization other input ε 1) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  exact h.congr fun θ ↦ (trineEndpointNativeLinearization_affine other input ε θ).symm

/-- The Dyson propagator is the actual Hamiltonian flow differential at the
constant chord. The variational equation supplies the identification. -/
theorem trineInterpolatedFlow_mfderiv_eq_propagator
    (other input : Bool) (ε θ t : ℝ) (v : TrineArcFibre) :
    mfderiv I₃ I₃ (trineInterpolatedFlow ε θ t) (globalArcEndPoint other input) v =
      dysonSeriesLeft (fun _ ↦ trineEndpointNativeLinearization other input ε θ) t v := by
  let L := trineEndpointNativeLinearization other input ε θ
  let u (t : ℝ) : TrineArcFibre :=
    mfderiv I₃ I₃ (trineInterpolatedFlow ε θ t) (globalArcEndPoint other input) v
  have hu (t : ℝ) : HasDerivAt u (L (u t)) t := by
    have h := (hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero
      (trineInterpolatedField_smooth ε θ)
      (fun _ ↦ trineInterpolatedHamiltonian_vectorField_endpoint other input ε θ) 0 t).clm_apply
        (hasDerivAt_const t v)
    simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero] at h
    convert! h using 1
  have he := eq_dysonSeriesLeft_apply (M := fun _ ↦ L) continuous_const hu t
  have hzero : u 0 = v := by
    simp only [u, trineInterpolatedFlow, mfderiv_timeDependentFlowOf_self]
    rfl
  rw [hzero] at he
  exact he

/-- The spectral transversality input follows from the actual native flow and
brane tangent planes for all four ends and every real interpolation parameter. -/
theorem trineEndpoint_transverseChordPlanes (other input : Bool)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) (θ : ℝ) :
    StripGluing.TransverseChordPlanes
      (fun _ ↦ trineEndpointNativeLinearization other input ε θ)
      (trineEndpointPlane other input false) (trineEndpointPlane other input true) := by
  unfold StripGluing.TransverseChordPlanes
  apply Submodule.disjoint_def.mpr
  intro v h₀ h₁
  have hl := (mem_trineEndpointPlane_iff other input false v).mp h₀
  change dysonSeriesLeft (fun _ ↦ trineEndpointNativeLinearization other input ε θ) 1 v ∈
    trineEndpointPlane other input true at h₁
  rw [← trineInterpolatedFlow_mfderiv_eq_propagator] at h₁
  exact trineInterpolatedFlow_endpoint_nondegenerate other input hε hπ θ v hl
    ((mem_trineEndpointPlane_iff other input true _).mp h₁)

/-- One positive gap works at all four actual endpoints for every parameter
in a compact family, every continuous family of endpoint complex structures,
and both signed exponential shifts. The only parameter hypotheses are
continuity and compactness; all native chord transversality is proved above. -/
theorem exists_trineEndpoint_uniform_weighted_gap
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (θ : X → ℝ) (hθ : Continuous θ)
    (J : Bool → Bool → X × ℝ → AlmostComplexStructure TrineArcFibre)
    (hJ : ∀ other input, Continuous (J other input)) :
    ∃ γ > 0, ∀ (other input : Bool) (x : X) (δ : ℝ), |δ| ≤ γ →
      ∀ v : ℝ → TrineArcFibre, ContDiffOn ℝ 1 v (Icc 0 1) →
      (trineArcBrane false).TangentAt (globalArcEndPoint other input) (v 0) →
      (trineArcBrane true).TangentAt (globalArcEndPoint other input) (v 1) →
      γ ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
        ∫ t in Icc (0 : ℝ) 1,
          ‖TauCeti.Floer.asymptoticOperator (fun t ↦ J other input (x, t))
            (fun _ ↦ trineEndpointNativeLinearization other input ε (θ x)) v t -
              δ • v t‖ ^ 2 := by
  classical
  have hlocal (p : Bool × Bool) := exists_uniform_compact_weighted_chord_gap
    (fun x ↦ trineEndpointNativeLinearization p.1 p.2 ε (θ x))
    ((continuous_trineEndpointNativeLinearization p.1 p.2 ε).comp hθ)
    (J p.1 p.2) (hJ p.1 p.2)
    (trineEndpointPlane p.1 p.2 false) (trineEndpointPlane p.1 p.2 true)
    (fun x ↦ trineEndpoint_transverseChordPlanes p.1 p.2 hε hπ (θ x))
  choose γ hγ hgap using hlocal
  have hn : (Finset.univ : Finset (Bool × Bool)).Nonempty := by simp
  let gap := Finset.univ.inf' hn γ
  have hpos : 0 < gap := (Finset.lt_inf'_iff hn).mpr fun p _ ↦ hγ p
  refine ⟨gap, hpos, fun other input x δ hδ v hv h₀ h₁ ↦ ?_⟩
  have hle : gap ≤ γ (other, input) := Finset.inf'_le _ (Finset.mem_univ _)
  have hi : 0 ≤ ∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hle 2) hi).trans
    (hgap (other, input) x δ (hδ.trans hle) v hv
      ((mem_trineEndpointPlane_iff other input false (v 0)).mpr h₀)
      ((mem_trineEndpointPlane_iff other input true (v 1)).mpr h₁))

/-- In particular, the actual product-round complex structure has a common
positive gap for all four native ends throughout the closed Hamiltonian
interpolation. At parameter one this is the actual first-sphere height. -/
theorem exists_trineEndpoint_round_weighted_gap
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > 0, ∀ (other input : Bool) (θ : ℝ), θ ∈ Icc (0 : ℝ) 1 →
      ∀ δ : ℝ, |δ| ≤ γ → ∀ v : ℝ → TrineArcFibre,
      ContDiffOn ℝ 1 v (Icc 0 1) →
      (trineArcBrane false).TangentAt (globalArcEndPoint other input) (v 0) →
      (trineArcBrane true).TangentAt (globalArcEndPoint other input) (v 1) →
      γ ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
        ∫ t in Icc (0 : ℝ) 1,
          ‖TauCeti.Floer.asymptoticOperator
            (fun _ ↦ Floer.triangleProductStructure.almostComplexStructureAt
              (globalArcEndPoint other input))
            (fun _ ↦ trineEndpointNativeLinearization other input ε θ) v t - δ • v t‖ ^ 2 := by
  obtain ⟨γ, hγ, hbound⟩ := exists_trineEndpoint_uniform_weighted_gap hε hπ
    (fun θ : Set.Icc (0 : ℝ) 1 ↦ θ.val) continuous_subtype_val
    (fun other input _ ↦ Floer.triangleProductStructure.almostComplexStructureAt
      (globalArcEndPoint other input)) (fun _ _ ↦ continuous_const)
  exact ⟨γ, hγ, fun other input θ hθ δ hδ v hv h₀ h₁ ↦
    hbound other input ⟨θ, hθ⟩ δ hδ v hv h₀ h₁⟩

/-- The actual round end operators have no nonzero smooth eigenpath at any
sufficiently small signed eigenvalue, uniformly at all four ends and through
the entire Hamiltonian interpolation. The equation is needed only in the
open time interval; the conclusion includes both boundary values. -/
theorem exists_trineEndpoint_round_no_small_eigenvalues
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > 0, ∀ (other input : Bool) (θ : ℝ), θ ∈ Icc (0 : ℝ) 1 →
      ∀ η : ℝ, |η| ≤ γ → ∀ v : ℝ → TrineArcFibre,
      ContDiffOn ℝ 1 v (Icc 0 1) →
      (trineArcBrane false).TangentAt (globalArcEndPoint other input) (v 0) →
      (trineArcBrane true).TangentAt (globalArcEndPoint other input) (v 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1,
        TauCeti.Floer.asymptoticOperator
          (fun _ ↦ Floer.triangleProductStructure.almostComplexStructureAt
            (globalArcEndPoint other input))
          (fun _ ↦ trineEndpointNativeLinearization other input ε θ) v t = η • v t) →
      EqOn v 0 (Icc (0 : ℝ) 1) := by
  obtain ⟨γ, hγ, hbound⟩ := exists_trineEndpoint_round_weighted_gap hε hπ
  refine ⟨γ, hγ, fun other input θ hθ η hη v hv h₀ h₁ heq ↦ ?_⟩
  have hrhs : (∫ t in Icc (0 : ℝ) 1,
      ‖TauCeti.Floer.asymptoticOperator
        (fun _ ↦ Floer.triangleProductStructure.almostComplexStructureAt
          (globalArcEndPoint other input))
        (fun _ ↦ trineEndpointNativeLinearization other input ε θ) v t - η • v t‖ ^ 2) = 0 := by
    rw [integral_Icc_eq_integral_Ioo]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [heq t ht, sub_self, norm_zero, zero_pow two_ne_zero]
  have hint : (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) = 0 := by
    have hb := hbound other input θ hθ η hη v hv h₀ h₁
    rw [hrhs] at hb
    exact le_antisymm (nonpos_of_mul_nonpos_right hb (sq_pos_of_pos hγ))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae : v =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    have hn := (integral_eq_zero_iff_of_nonneg (fun t ↦ sq_nonneg ‖v t‖)
      (hv.continuousOn.norm.pow 2).integrableOn_Icc).mp hint
    filter_upwards [hn] with t ht
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ht)
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae hv.continuousOn continuousOn_const

end JainFirst.Pairwise.TrineAmbient
