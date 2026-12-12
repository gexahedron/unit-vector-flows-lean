module

public import JainFirst.Unconditional.RelativeContinuationUniversal.CompactStructure
public import JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation

/-!
# Surjectivity of the retained compact joint section at a positive neck

At a fixed positive neck the column in direction (0, scale⁻¹ a) is the
original forward Hamiltonian direction a at the actual round-trip datum.
The pointwise differentiation is justified by the retained smooth zeroth
coefficient. The state block and the target stay unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationSection NativeRelativeContinuationUniversal
  Unconditional.RelativeContinuationUniversal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 6000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × HilbertParameters
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

private local instance compactActualStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance compactActualStateParameterNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4 × Parameter) :=
  Prod.normedSpace

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Fibre" => Dart Edge → R²
local notation "Jet" => CompactReadoutJet (Dart Edge)
local notation "TargetLp" => StripLp (E := Fibre) 4

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}

variable {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : Λ} {p₀ : Parameter}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

namespace RetainedCompactSectionConstruction

variable (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)


local notation "datum" q:max => selectedCompactRelativeData Qf Qr bf br (Prod.fst q) (Prod.snd q)
local notation "tube" => P.reference.tube
local notation "invScale" => (relativeScale (Prod.fst p₀))⁻¹

/-- An affine variation inside the prescribed forward perturbations, with
no variation of either previously chosen comparison parameter. -/
theorem compact_parameter_line (hT : 0 < p₀.1) (a : Λ) (r : ℝ) :
    datum (p₀ + r • ((0 : ℝ), invScale • a)) =
      (datum p₀).perturbHamiltonian (Qf.family.perturbation a) r := by
  apply continuationData_eq_of_coefficients
  · ext q
    rcases q with ⟨z,x⟩
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,
      selectedCompactRelativeData,relativeData,ContinuationData.perturbHamiltonian_apply,
      Qf.family.perturbation_add,Qf.family.perturbation_smul]
    have hcalc (h k l d : ℝ) (hd : d ≠ 0) :
        h - d * (k + r * (d⁻¹ * l)) = h - d * k - r * l := by
      rw [mul_add, mul_left_comm d r, ← mul_assoc d d⁻¹, mul_inv_cancel₀ hd,
        one_mul, sub_add_eq_sub_sub]
    exact hcalc _ _ _ _ (relativeScale_pos hT).ne'
  · simp only [Prod.fst_add,Prod.smul_fst,smul_zero,add_zero,
      selectedCompactRelativeData,relativeData_complexStructure]
    rfl

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]

/-- Recover the actual pointwise column from the parameter differential.
This step differentiates the whole section at the original parameters. -/
theorem compact_parameter_readout (hT : 0 < p₀.1) (a : Λ)
    {z : Point} (hz : z ∈ Floer.openStrip) :
    fderiv ℝ (fun q : Parameter ↦
      ((tube).frame 0 z : Fibre ≃L[ℝ] Fibre)
        (continuationNativeResidual (datum q) ((tube).map 0) z))
      p₀ (0,invScale • a) =
      ((tube).frame 0 z : Fibre ≃L[ℝ] Fibre)
        (continuationHamiltonianDirection (datum p₀) u.map (Qf.family.perturbation a) z) := by
  have hBg : P.reference.background z ∈ P.reference.backgroundDomain :=
    P.reference.background_mem (subset_closure (mem_range_self z))
  have hAt : ContDiffAt ℝ ∞ P.zeroth (p₀,P.reference.background z,(0 : Fibre)) :=
    P.zeroth_smooth.contDiffAt ((isOpen_univ.prod
      (P.reference.backgroundDomain_open.prod isOpen_ball)).mem_nhds
        ⟨mem_univ _,hBg,mem_ball_self (tube).radius_pos⟩)
  have he : ContDiff ℝ ∞ (fun q : Parameter ↦ (q,P.reference.background z,(0 : Fibre))) :=
    contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  have hd : DifferentiableAt ℝ
      (fun q : Parameter ↦ P.zeroth (q,P.reference.background z,0)) p₀ :=
    (hAt.comp p₀ he.contDiffAt).differentiableAt (by simp)
  apply fderiv_apply_of_affine_line
  · apply hd.congr_of_eventuallyEq
    filter_upwards [compactNeckNeighborhood_mem_nhds p₀] with q hq
    exact ((P.zeroth_native q hq z hz 0 (mem_ball_self (tube).radius_pos)).trans
      ((tube).continuationZerothResidualInFrame_eq_framed_origin (datum q) hz)).symm
  · intro r
    rw [compact_parameter_line (Qf := Qf) (Qr := Qr) (bf := bf) (br := br) hT a r,continuationNativeResidual_perturbHamiltonian,
      map_add,map_smul]
    have hm : (continuationHamiltonianDirection (datum p₀) ((tube).map 0)
          (Qf.family.perturbation a) z : Fibre) =
        (continuationHamiltonianDirection (datum p₀) u.map (Qf.family.perturbation a) z : Fibre) :=
      congrArg (fun m ↦ (continuationHamiltonianDirection (datum p₀) m
        (Qf.family.perturbation a) z : Fibre)) P.reference.map_zero
    rw [hm]

/-- The state and original Hilbert parameter already span the target.
The neck component of the preimage may be taken to be zero. -/
theorem compact_joint_surjective (hT : 0 < p₀.1) (hFred : P.linearization.IsFredholm) :
    Surjective (fderiv ℝ P.sectionMap (0,p₀)) := by
  obtain ⟨Bparam,_,_,_,hD,hState,hParam,_⟩ := P.nativeSection
  let j : Λ →L[ℝ] Parameter := invScale • (ContinuousLinearMap.inr ℝ ℝ Λ)
  let Bc := Bparam.comp j
  have hB (a : Λ) : Bc a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      (tube).frame 0 z (continuationHamiltonianDirection (datum p₀) u.map
        (Qf.family.perturbation a) z) := by
    have hj : j a = ((0 : ℝ),invScale • a) := by
      change invScale • ((0 : ℝ),a) = _
      exact Prod.ext (smul_zero _) rfl
    change Bparam (j a) =ᵐ[ν] _
    rw [hj]
    filter_upwards [hParam (0,invScale • a),
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z h hz
    exact h.trans (congrArg (fun x : Fibre ↦ Real.exp (δ * |z.1|) • x)
      (P.compact_parameter_readout hT a hz))
  have hOnto := surjective_at_actual_structure
    (cobordismFixedBoundary_sphereProductInclusion (Dart Edge))
    (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate Qf.family
    (datum p₀) u tube P.reference.map_zero P.linearization Bc hState hB hFred
    isOpen_sourceCore sourceCore_nonempty subset_rfl (fun _ _ ↦ mem_univ _)
  rw [hD.fderiv]
  intro y
  obtain ⟨⟨b,a⟩,h⟩ := hOnto y
  exact ⟨(b,j a),h⟩

end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection
