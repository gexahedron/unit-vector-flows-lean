module

public import JainFirst.Pairwise.NativeSelectedContinuationUniversalTests
public import JainFirst.Unconditional.ContinuationData.PerturbationCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all JainFirst.StripComplexRealization

/-!
# The actual parameter derivative of the retained continuation family

The admissible Hilbert family changes the native residual affinely by its
permitted Hamiltonian directions. We realize that pointwise affine part as a
bounded linear map, using the family's original direction estimate. Its
derivative at every parameter is therefore the same Hamiltonian direction.

The final identification reads the actual native parameter block as the
original permitted Hamiltonian direction. It keeps the original parameter
space, family, physical map, frame and exponential weight throughout.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationUniversal

open Analysis Floer NativeInterface.V2 Native.StripAnalysis UREG
  Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters
local notation "Ω" => openComplexStrip
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ν" => (volume.restrict (Ω : Set ℂ) : Measure ℂ)
local notation "ρ" => Complex.equivRealProdCLM

variable {E H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}

/-- The closure of the prescribed perturbation window is inside the original
open strip, in the same complex source coordinates used for the equation. -/
theorem sourceCore_subset_nativeComplexStrip :
    closure sourceCore ⊆ (Ω : Set ℂ) := by
  intro z hz
  exact (closure_sourceCore_subset_band hz).2

/-- The original Hamiltonian variation is linear in its Hilbert parameter at
each physical source point. No replacement family of directions is selected. -/
def framedHamiltonianParameterLinear
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (u : C(Square, M))
    (frame : ∀ w : Point, TangentSpace I (stripMap u w) ≃L[ℝ] V)
    (w : Point) : Λ →ₗ[ℝ] V where
  toFun b := frame w (continuationHamiltonianDirection D₀ u (F.perturbation b) w)
  map_add' b₁ b₂ := by
    unfold continuationHamiltonianDirection
    have hfun : (fun x : M ↦ F.perturbation (b₁ + b₂) (w, x)) =
        (fun x ↦ F.perturbation b₁ (w, x)) + (fun x ↦ F.perturbation b₂ (w, x)) :=
      funext fun x ↦ F.perturbation_add b₁ b₂ (w, x)
    have hd₁ : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ F.perturbation b₁ (w, x))
        (stripMap u w) :=
      ((F.perturbation b₁).contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have hd₂ : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ F.perturbation b₂ (w, x))
        (stripMap u w) :=
      ((F.perturbation b₂).contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    rw [hfun, form.hamiltonianVectorField_add hd₁ hd₂, map_add, map_add]
  map_smul' r b := by
    unfold continuationHamiltonianDirection
    have hfun : (fun x : M ↦ F.perturbation (r • b) (w, x)) =
        r • (fun x ↦ F.perturbation b (w, x)) :=
      funext fun x ↦ F.perturbation_smul r b (w, x)
    rw [hfun, form.hamiltonianVectorField_const_smul, map_smul, map_smul]
    simp only [RingHom.id_apply]

/-- The original family estimate makes each physical parameter evaluation a
bounded linear map on the unchanged Hilbert parameter space. -/
def framedHamiltonianParameter
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (u : C(Square, M))
    (frame : ∀ w : Point, TangentSpace I (stripMap u w) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame (ρ z) (v z)) Ω)
    (z : ℂ) (hz : z ∈ Ω) : Λ →L[ℝ] V := by
  let C := Classical.choose (F.frame_direction_bound
    sourceCore_subset_nativeComplexStrip u (fun z ↦ frame (ρ z)) hframe)
  have hC := Classical.choose_spec (F.frame_direction_bound
    sourceCore_subset_nativeComplexStrip u (fun z ↦ frame (ρ z)) hframe)
  exact (framedHamiltonianParameterLinear F u frame (ρ z)).mkContinuous C
    (fun b ↦ (hC.2 b z).2 hz)

@[simp] theorem framedHamiltonianParameter_apply
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (u : C(Square, M))
    (frame : ∀ w : Point, TangentSpace I (stripMap u w) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame (ρ z) (v z)) Ω)
    (z : ℂ) (hz : z ∈ Ω) (b : Λ) :
    framedHamiltonianParameter F u frame hframe z hz b =
      frame (ρ z) (continuationHamiltonianDirection D₀ u (F.perturbation b) (ρ z)) := rfl

/-- The exact nonlinear affine identity determines the full Hilbert
parameter derivative at every parameter of the same family. -/
theorem framedResidual_hasFDerivAt
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (u : C(Square, M))
    (frame : ∀ w : Point, TangentSpace I (stripMap u w) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame (ρ z) (v z)) Ω)
    (a₀ : Λ) (z : ℂ) (hz : z ∈ Ω) :
    HasFDerivAt
      (fun a ↦ frame (ρ z) (continuationNativeResidual (F.data a) u (ρ z)))
      (framedHamiltonianParameter F u frame hframe z hz) a₀ := by
  have h := (framedHamiltonianParameter F u frame hframe z hz).hasFDerivAt
    (x := a₀) |>.const_add (frame (ρ z) (continuationNativeResidual D₀ u (ρ z)))
  convert h using 1
  ext a
  rw [F.residual_affine, map_add, framedHamiltonianParameter_apply]

/-- The actual framed derivative has exactly the original Hamiltonian
variation as its value, independently of the current Hilbert parameter. -/
theorem fderiv_framedResidual_apply
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (u : C(Square, M))
    (frame : ∀ w : Point, TangentSpace I (stripMap u w) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame (ρ z) (v z)) Ω)
    (a₀ a : Λ) (z : ℂ) (hz : z ∈ Ω) :
    fderiv ℝ (fun b ↦ frame (ρ z) (continuationNativeResidual (F.data b) u (ρ z))) a₀ a =
      frame (ρ z) (continuationHamiltonianDirection D₀ u (F.perturbation a) (ρ z)) := by
  rw [(framedResidual_hasFDerivAt F u frame hframe a₀ z hz).fderiv]
  exact framedHamiltonianParameter_apply F u frame hframe z hz a

/-- The literal native exponential weight is continuous on the open strip. -/
theorem continuousOn_nativeContinuationWeight (δ : ℝ) :
    ContinuousOn (fun z : ℂ ↦ Real.exp (δ * |z.re|)) Ω :=
  (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re.abs)).continuousOn

/-- After the fixed target-coordinate isometry, the actual parameter block
has exactly the original permitted-Hamiltonian readout. The original source
parameter and physical map are not changed. -/
theorem nativeParameter_readout
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (u : C(Square, M))
    (frame : ∀ w : Point, TangentSpace I (stripMap u w) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame (ρ z) (v z)) Ω)
    (δ : ℝ) (a₀ : Λ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : Λ →L[ℝ] StripLp (E := V) p)
    (hB : ∀ a : Λ, B a =ᵐ[μ] fun w ↦ Real.exp (δ * |w.1|) •
      fderiv ℝ (fun b ↦ frame w (continuationNativeResidual (F.data b) u w)) a₀ a)
    (a : Λ) :
    nativeComplexStripLpEquiv p (B a) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.re|) •
      frame (ρ z) (continuationHamiltonianDirection D₀ u (F.perturbation a) (ρ z)) := by
  filter_upwards [nativeComplex_readout (B a) (hB a),
    ae_restrict_mem openComplexStrip.isOpen.measurableSet] with z hActual hz
  rw [hActual, fderiv_framedResidual_apply F u frame hframe a₀ a z hz]
  simp only [Complex.equivRealProdCLM_apply]

end JainFirst.Pairwise.NativeSelectedContinuationUniversal
