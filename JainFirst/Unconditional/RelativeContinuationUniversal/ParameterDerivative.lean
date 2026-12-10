module

public import JainFirst.Pairwise.NativeRelativeContinuationTranslatedDensity
public import JainFirst.Pairwise.NativeRelativeContinuationSectionFamily
import Mathlib.Analysis.Calculus.Deriv.Comp
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation

/-!
# The original relative parameter columns of the joint section

At a fixed neck, the actual two-window Hamiltonian is affine in the two
original relative Hilbert parameters. Its exact affine-line identity reads
the corresponding columns of the full joint derivative as the original
effective translated Hamiltonian directions. A neck-dependent physical map
and frame are retained inside that joint derivative: they are constant only
along the explicitly chosen relative-parameter directions.

The final completed-space readout takes the original finite coefficient
realization and its native readback. Pointwise differentiability follows from
those coefficients; it is not a new transversality or boundedness premise.
No weight, physical map, chart, parameter or continuation datum is selected.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeContinuationUniversal

open JainFirst.Analysis JainFirst.Floer JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Differential

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A specified affine line determines the value of the actual Fréchet
derivative in that direction, without replacing the full derivative. -/
theorem fderiv_apply_of_affine_line
    (f : X → Y) (x v : X) (w : Y)
    (hf : DifferentiableAt ℝ f x)
    (hline : ∀ r : ℝ, f (x + r • v) = f x + r • w) :
    fderiv ℝ f x v = w := by
  have hcurve : HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun r : ℝ ↦ f (x + r • v)) (fderiv ℝ f x v) 0 :=
    hf'.comp_hasDerivAt (0 : ℝ) hcurve
  have htarget : HasDerivAt (fun r : ℝ ↦ f x + r • w) w 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (f x)
  have heq : (fun r : ℝ ↦ f (x + r • v)) = fun r : ℝ ↦ f x + r • w :=
    funext hline
  rw [heq] at hcomp
  exact hcomp.unique htarget

end Differential

section Native

variable {E H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)

/-- The literal original family along an arbitrary relative-parameter line
is the original datum perturbed by its effective translated Hamiltonian.
The neck and both previously selected comparison parameters stay fixed. -/
theorem translatedData_parameter_line
    (T : ℝ) (c dc : Λ × Λ) (r : ℝ) :
    translatedData Kplus Kminus bplus bminus T (c + r • dc) =
      (translatedData Kplus Kminus bplus bminus T c).perturbHamiltonian
        (effectiveTranslatedPerturbation Kplus Kminus T dc) r := by
  apply continuationData_eq_of_coefficients
  · ext q
    rcases q with ⟨⟨s, t⟩, x⟩
    simp only [translatedData, data_hamiltonian, shiftedParameter,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_add, Kplus.perturbation_add, Kminus.perturbation_add,
      Kplus.perturbation_smul, Kminus.perturbation_smul,
      ContinuationData.perturbHamiltonian_apply,
      effectiveTranslatedPerturbation, continuationHamiltonianCutoff,
      ContMDiffMap.coeFn_mk, translatedPerturbation, neckPerturbation_apply,
      smul_eq_mul]
    ring
  · rfl

/-- The same affine line acts on the native residual at its unchanged
physical map, including a candidate which is not itself a solution. -/
theorem translatedData_residual_parameter_line
    (T : ℝ) (c dc : Λ × Λ) (r : ℝ)
    (u : C(Square, M)) (z : Point) :
    continuationNativeResidual
        (translatedData Kplus Kminus bplus bminus T (c + r • dc)) u z =
      continuationNativeResidual (translatedData Kplus Kminus bplus bminus T c) u z +
        r • continuationHamiltonianDirection
          (translatedData Kplus Kminus bplus bminus T c) u
          (effectiveTranslatedPerturbation Kplus Kminus T dc) z := by
  rw [translatedData_parameter_line]
  exact continuationNativeResidual_perturbHamiltonian _ u _ z r

/-- The relative column of a full geometric/Hilbert derivative has the
original effective Hamiltonian readout. The physical map and frame may
vary with the neck and remain inside the differentiated expression. -/
theorem fderiv_neckGauge_relativeDirection
    (physicalMap : ℝ → C(Square, M)) (frame : ℝ → Point → E →L[ℝ] V)
    (p₀ : Parameter) (dc : Λ × Λ) (z : Point)
    (hDiff : DifferentiableAt ℝ
      (fun p : Parameter ↦ frame p.1 z
        (continuationNativeResidual
          (translatedData Kplus Kminus bplus bminus p.1 p.2) (physicalMap p.1) z)) p₀) :
    fderiv ℝ
        (fun p : Parameter ↦ frame p.1 z
          (continuationNativeResidual
            (translatedData Kplus Kminus bplus bminus p.1 p.2) (physicalMap p.1) z))
        p₀ (0, dc) =
      frame p₀.1 z (continuationHamiltonianDirection
        (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) (physicalMap p₀.1)
        (effectiveTranslatedPerturbation Kplus Kminus p₀.1 dc) z) := by
  apply fderiv_apply_of_affine_line _ p₀ (0, dc) _ hDiff
  intro r
  have hp : p₀ + r • (0, dc) = (p₀.1, p₀.2 + r • dc) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
    · rfl
  let v : E := continuationNativeResidual
    (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) (physicalMap p₀.1) z
  let w : E := continuationHamiltonianDirection
    (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) (physicalMap p₀.1)
    (effectiveTranslatedPerturbation Kplus Kminus p₀.1 dc) z
  calc
    _ = frame p₀.1 z (continuationNativeResidual
        (translatedData Kplus Kminus bplus bminus p₀.1 (p₀.2 + r • dc))
        (physicalMap p₀.1) z) :=
      congrArg (fun p : Parameter ↦ frame p.1 z (continuationNativeResidual
        (translatedData Kplus Kminus bplus bminus p.1 p.2) (physicalMap p.1) z)) hp
    _ = frame p₀.1 z (v + r • w) :=
      congrArg (frame p₀.1 z) (translatedData_residual_parameter_line
        Kplus Kminus bplus bminus p₀.1 p₀.2 dc r (physicalMap p₀.1) z)
    _ = frame p₀.1 z v + r • frame p₀.1 z w := by
      rw [map_add, map_smul]

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Smoothness of the supplied original coefficients proves
differentiability of their literal physical readout at the same parameter.
Only the already supplied native coefficient equality is used. -/
theorem differentiableAt_neckGaugeResidual_of_coefficients
    (physicalMap : ℝ → C(Square, M)) (frame : ℝ → Point → E →L[ℝ] V)
    (p₀ : Parameter) (z : Point)
    (background : Z) (U : Set Z) (hU : IsOpen U) (hBg : background ∈ U)
    (radius : ℝ) (hRadius : 0 < radius)
    (F : Parameter × (Z × E) → V)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) radius)))
    (N : Set Parameter) (hN : N ∈ 𝓝 p₀)
    (hRead : ∀ p ∈ N, F (p, background, 0) =
      frame p.1 z (continuationNativeResidual
        (translatedData Kplus Kminus bplus bminus p.1 p.2) (physicalMap p.1) z)) :
    DifferentiableAt ℝ
      (fun p : Parameter ↦ frame p.1 z
        (continuationNativeResidual
          (translatedData Kplus Kminus bplus bminus p.1 p.2) (physicalMap p.1) z)) p₀ := by
  have hFAt : ContDiffAt ℝ ∞ F (p₀, background, (0 : E)) :=
    hF.contDiffAt ((isOpen_univ.prod (hU.prod isOpen_ball)).mem_nhds
      ⟨mem_univ _, hBg, mem_ball_self hRadius⟩)
  have he : ContDiff ℝ ∞ (fun p : Parameter ↦ (p, background, (0 : E))) :=
    contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  have hd : DifferentiableAt ℝ (fun p : Parameter ↦ F (p, background, 0)) p₀ :=
    (hFAt.comp p₀ he.contDiffAt).differentiableAt (by simp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hN] with p hp
  exact (hRead p hp).symm

/-- Read the relative columns of the original completed parameter block in
its original weighted target. No new section or operator is constructed.
The actual coefficient realization discharges pointwise differentiability. -/
theorem parameterBlock_relative_readout
    (physicalMap : ℝ → C(Square, M)) (frame : ℝ → Point → E →L[ℝ] V)
    (p₀ : Parameter) (δ : ℝ)
    (background : Point → Z) (U : Set Z) (hU : IsOpen U)
    (hBg : ∀ z ∈ openStrip, background z ∈ U)
    (radius : ℝ) (hRadius : 0 < radius)
    (F : Parameter × (Z × E) → V)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) radius)))
    (N : Set Parameter) (hN : N ∈ 𝓝 p₀)
    (hRead : ∀ p ∈ N, ∀ z ∈ openStrip, F (p, background z, 0) =
      frame p.1 z (continuationNativeResidual
        (translatedData Kplus Kminus bplus bminus p.1 p.2) (physicalMap p.1) z))
    (Bparam : Parameter →L[ℝ] StripLp (E := V) 4)
    (hBparam : ∀ p : Parameter, Bparam p =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
      fderiv ℝ (fun q : Parameter ↦ frame q.1 z
        (continuationNativeResidual
          (translatedData Kplus Kminus bplus bminus q.1 q.2) (physicalMap q.1) z)) p₀ p)
    (dc : Λ × Λ) :
    Bparam (0, dc) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
      frame p₀.1 z (continuationHamiltonianDirection
        (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) (physicalMap p₀.1)
        (effectiveTranslatedPerturbation Kplus Kminus p₀.1 dc) z) := by
  filter_upwards [hBparam (0, dc),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hB hz
  rw [hB, fderiv_neckGauge_relativeDirection Kplus Kminus bplus bminus
    physicalMap frame p₀ dc z
    (differentiableAt_neckGaugeResidual_of_coefficients Kplus Kminus bplus bminus
      physicalMap frame p₀ z (background z) U hU (hBg z hz) radius hRadius
      F hF N hN (fun p hp ↦ hRead p hp z hz))]

end Native

section SpatialCoefficients

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

omit [ProperSpace E] [ProperSpace Z] in
/-- The native coefficient readback of the supplied completed tube directly
discharges the relative-parameter formula. The gauge may move the physical
map and frame with the neck; both remain in the full differentiated residual.
Its original source, radius, state zero, target and positive weight are kept. -/
theorem parameterBlock_relative_readout_of_spatialCoefficients
    (S : SpatialStripTube I (M := M) δ planes)
    (g : ℝ → ContinuationTubeGauge I (M := M)) (p₀ : Parameter)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (hBg : background ∈ boundedCompositionDomain U)
    (F : Parameter × (Z × E) → E)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
    (N : Set Parameter) (hN : N ∈ 𝓝 p₀)
    (hFnative : ∀ p ∈ N, ∀ z ∈ openStrip, ∀ x ∈ ball (0 : E) S.radius,
      F (p, background z, x) =
        (S.postcomposeContinuationGauge (g p.1)).continuationZerothResidualInFrame
          (translatedData Kplus Kminus bplus bminus p.1 p.2) z x)
    (Bparam : Parameter →L[ℝ] StripLp (E := E) 4)
    (hBparam : ∀ p : Parameter, Bparam p =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
      fderiv ℝ (fun q : Parameter ↦
        (S.postcomposeContinuationGauge (g q.1)).frame 0 z
          (continuationNativeResidual
            (translatedData Kplus Kminus bplus bminus q.1 q.2)
            ((S.postcomposeContinuationGauge (g q.1)).map 0) z)) p₀ p)
    (dc : Λ × Λ) :
    Bparam (0, dc) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
      (S.postcomposeContinuationGauge (g p₀.1)).frame 0 z
        (continuationHamiltonianDirection
          (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2)
          ((S.postcomposeContinuationGauge (g p₀.1)).map 0)
          (effectiveTranslatedPerturbation Kplus Kminus p₀.1 dc) z) := by
  apply parameterBlock_relative_readout Kplus Kminus bplus bminus
    (fun T ↦ (S.postcomposeContinuationGauge (g T)).map 0)
    (fun T z ↦ ((S.postcomposeContinuationGauge (g T)).frame 0 z).toContinuousLinearMap)
    p₀ δ background U hU
    (fun z _ ↦ hBg (subset_closure (mem_range_self z)))
    S.radius S.radius_pos F hF N hN ?_ Bparam hBparam dc
  intro p hp z hz
  exact (hFnative p hp z hz 0 (mem_ball_self S.radius_pos)).trans
    ((S.postcomposeContinuationGauge (g p.1)).continuationZerothResidualInFrame_eq_framed_origin
      (translatedData Kplus Kminus bplus bminus p.1 p.2) hz)

end SpatialCoefficients

end JainFirst.Unconditional.RelativeContinuationUniversal
