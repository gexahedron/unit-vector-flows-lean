module

public import JainFirst.Pairwise.TrineKleinHilbertDerivative
public import JainFirst.Native.NativeKleinHilbertWeighted
import all JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.Native.NativeRelativeHilbertDerivative
import all JainFirst.Native.NativeKleinCayleyFields
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# The four ambient evaluations in the actual parameter derivative

The four terms are correlated: all read the same ambient field at their
actual companion points. The derivative of the compatible structure and
the original physical frame act on this entire sum.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Metric Set TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => Fin 3 → Vec3
local notation "End" => Fibre →L[ℝ] Fibre
local notation "AmbientEnd" => Ambient →L[ℝ] Ambient
local notation "Time" => ℝ × TrineProduct
local notation "Point" => ℝ × ℝ
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "Λ" => HilbertParameters

/-- The native companion points, in the order of the four-term field. -/
def trineKleinHilbertCompanion (q : Time) : Fin 4 → Time :=
  ![q, (q.1, ambientAntipode q.2), (q.1, swapLast q.2),
    (q.1, swapLast (ambientAntipode q.2))]

/-- Ambient time-target points used by the single common field. -/
def trineKleinHilbertAmbientCompanion (q : Time) (i : Fin 4) : ℝ × Ambient :=
  ((trineKleinHilbertCompanion q i).1,
    trineSpatialInclusion (trineKleinHilbertCompanion q i).2)

/-- The exact cutoff, native restriction and compatible projection. -/
def trineKleinHilbertAmbientRead (χ : ℝ × Ambient → ℝ) (q : Time) : AmbientEnd →L[ℝ] End :=
  (nativeCompatibleDirectionCLM trineProductForm J₀ q.2).comp
    ((spatialRestrictEndomorphismCLM (I := I₃) trineSpatialInclusion trineSpatialNormalize q.2).comp
      (χ (q.1, trineSpatialInclusion q.2) • ContinuousLinearMap.id ℝ AmbientEnd))

/-- Differential conjugation in the fixed native tangent model. -/
def trineKleinHilbertConjugate (g : TrineProduct ≃ₘ⟮I₃, I₃⟯ TrineProduct)
    (q : Time) : End →L[ℝ] End :=
  nativeEndPullbackParameterCLM g (fun _ ↦ ContinuousLinearMap.id ℝ End) q

/-- The four coefficient maps include the actual differential pullbacks. -/
def trineKleinHilbertAmbientCoefficient (χ : ℝ × Ambient → ℝ) (q : Time) :
    Fin 4 → AmbientEnd →L[ℝ] End :=
  ![trineKleinHilbertAmbientRead χ q,
    (trineKleinHilbertConjugate ambientAntipodeDiffeomorph q).comp
      (trineKleinHilbertAmbientRead χ (q.1, ambientAntipode q.2)),
    (trineKleinHilbertConjugate swapLast q).comp
      (trineKleinHilbertAmbientRead χ (q.1, swapLast q.2)),
    (trineKleinHilbertConjugate ambientAntipodeDiffeomorph q).comp
      ((trineKleinHilbertConjugate swapLast (q.1, ambientAntipode q.2)).comp
        (trineKleinHilbertAmbientRead χ (q.1, swapLast (ambientAntipode q.2))))]

private theorem trineKleinHilbertAmbientRead_apply
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (b : Λ) (q : Time) :
    trineKleinHilbertAmbientRead χ q
        (smoothAmbientHilbertMap K b (q.1, trineSpatialInclusion q.2)) =
      nativeRelativeHilbertCoefficient trineProductForm J₀
        trineSpatialInclusion trineSpatialNormalize K χ b q := by
  change nativeRelativeHilbertCoefficientCLM trineProductForm J₀
    trineSpatialInclusion trineSpatialNormalize K χ q b = _
  exact nativeRelativeHilbertCoefficientCLM_apply _ _ _ _ _ _ _ _

/-- The actual symmetric coefficient is the complete correlated ambient
sum; there is one Hilbert vector and one ambient field in all four terms. -/
theorem trineKleinHilbertCoefficient_eq_ambient_sum
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (b : Λ) (q : Time) :
    trineKleinHilbertCoefficient K χ b q =
      ∑ i : Fin 4, trineKleinHilbertAmbientCoefficient χ q i
        (smoothAmbientHilbertMap K b (trineKleinHilbertAmbientCompanion q i)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    trineKleinHilbertAmbientCoefficient, trineKleinHilbertAmbientCompanion,
    trineKleinHilbertCompanion, ContinuousLinearMap.comp_apply, add_zero,
    trineKleinHilbertAmbientRead_apply]
  unfold trineKleinHilbertCoefficient trineKleinCayleySum nativeKleinSum
  unfold trineKleinHilbertConjugate nativeEndPullbackParameterCLM nativeEndPullback
  simp only [Pi.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply]
  ac_rfl

/-- The unchanged physical frame and transverse velocity act on a native
coefficient variation after the Cayley differential. -/
def trineKleinHilbertResidualRead
    (base : StripData trineProductForm)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes) (w : Point) (C : End) :
    End →L[ℝ] Fibre :=
  (S.tube_frame w 0 (mem_ball_self S.radius_pos)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℝ Fibre
      (mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, 0)) w (0, 1) -
        chordVectorField base w.2 (S.tube (w, 0)))).comp
      (fderiv ℝ (compatibleCayleyFormula
        (show End from (J₀).toEndomorphism (S.tube (w, 0)))) C))

/-- Each companion has a definite ambient coefficient-to-residual map;
the four maps are then applied to one common field. -/
def trineKleinHilbertResidualAction
    (base : StripData trineProductForm) (χ : ℝ × Ambient → ℝ)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes) (w : Point) (C : End)
    (i : Fin 4) : AmbientEnd →L[ℝ] Fibre :=
  (trineKleinHilbertResidualRead base S w C).comp
    (trineKleinHilbertAmbientCoefficient χ (w.2, S.tube (w, 0)) i)

/-- The derivative of the actual physical residual is the finite companion
operator required by weighted ambient approximation. -/
theorem fderiv_trineKleinHilbert_pairZerothResidual_ambient_sum
    (base : StripData trineProductForm) (C₀ : ∀ q : Time, EndAt q.2)
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (r : ℝ)
    (pair : Λ → StripData trineProductForm)
    (hH : ∀ b, (pair b).hamiltonian = base.hamiltonian)
    (hCoeff : ∀ (b : Λ) (q : Time),
      (fun C : EndAt q.2 ↦
        C.toLinearMap ∈ ((hσ).symplecticFormAt q.2).compatibleCayleyBall
          ((J₀).almostComplexStructureAt q.2) ∧
        (pair b).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2) C)
        (C₀ q + trineKleinHilbertCoefficient K χ
          ((OpenPartialHomeomorph.univBall (0 : Λ) r) b) q))
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes) (w : Point) (b a : Λ) :
    let q : Time := (w.2, S.tube (w, 0))
    let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
    let C : End := C₀ q + trineKleinHilbertCoefficient K χ (θ b) q
    fderiv ℝ (fun param ↦ S.pairZerothResidualInFrame (pair param) w 0) b a =
      ∑ i : Fin 4, trineKleinHilbertResidualAction base χ S w C i
        (smoothAmbientHilbertMap K (fderiv ℝ θ b a) (trineKleinHilbertAmbientCompanion q i)) := by
  dsimp only
  rw [(fderiv_trineKleinHilbert_pairZerothResidual base C₀ K χ r pair hH hCoeff S w b a).2]
  change trineKleinHilbertResidualRead base S w _
    (trineKleinHilbertCoefficient K χ _ (w.2, S.tube (w, 0))) = _
  rw [trineKleinHilbertCoefficient_eq_ambient_sum K χ
    (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : Λ) r) b a) (w.2, S.tube (w, 0)), map_sum]
  rfl

/-- Where the fixed ambient cutoff is nonzero, its actual readout can
realize every native compatible coefficient direction exactly. -/
theorem exists_trineKleinHilbertAmbientRead_eq_compatible
    (χ : ℝ × Ambient → ℝ) (q : Time)
    (hχ : χ (q.1, trineSpatialInclusion q.2) ≠ 0)
    (B : EndAt q.2)
    (hB : B.toLinearMap ∈ ((hσ).symplecticFormAt q.2).compatibleTangentSpace
      ((J₀).almostComplexStructureAt q.2)) :
    ∃ Q : AmbientEnd, trineKleinHilbertAmbientRead χ q Q = B := by
  let field : ∀ p : Time, EndAt p.2 := fun _ ↦ B
  let Q : AmbientEnd := spatialAmbientEndomorphism trineSpatialInclusion
    trineSpatialNormalize field (q.1, trineSpatialInclusion q.2)
  have hQ : spatialRestrictEndomorphism trineSpatialInclusion trineSpatialNormalize q.2 Q = B :=
    spatialRestrictEndomorphism_spatialAmbientEndomorphism
      trineSpatialInclusion trineSpatialNormalize (sphereProductAmbientOpen (Fin 3)).isOpen
      contMDiff_trineSpatialInclusion contMDiffOn_trineSpatialNormalize
      (fun p _ ↦ trineSpatialInclusion_mem_ambientOpen p) trineSpatialNormalize_inclusion
      field q.1 q.2
  refine ⟨(χ (q.1, trineSpatialInclusion q.2))⁻¹ • ((1 / 4 : ℝ) • Q), ?_⟩
  change nativeCompatibleDirectionCLM trineProductForm J₀ q.2
    (spatialRestrictEndomorphismCLM (I := I₃) trineSpatialInclusion trineSpatialNormalize q.2
      (χ (q.1, trineSpatialInclusion q.2) •
        ((χ (q.1, trineSpatialInclusion q.2))⁻¹ • ((1 / 4 : ℝ) • Q)))) = B
  rw [smul_smul, mul_inv_cancel₀ hχ, one_smul, map_smul,
    spatialRestrictEndomorphismCLM_apply, hQ, map_smul,
    nativeCompatibleDirectionCLM_apply,
    nativeCompatibleDirection_of_mem trineProductForm J₀ hσ q.2 B hB, smul_smul]
  norm_num

/-- The distinguished actual companion action is onto whenever the
physical transverse velocity and the fixed free cutoff are nonzero. -/
theorem surjective_trineKleinHilbertResidualAction_zero
    (base : StripData trineProductForm) (χ : ℝ × Ambient → ℝ)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes) (w : Point) (C : End)
    (hC : C.toLinearMap ∈ ((hσ).symplecticFormAt (S.tube (w, 0))).compatibleCayleyBall
      ((J₀).almostComplexStructureAt (S.tube (w, 0))))
    (hχ : χ (w.2, trineSpatialInclusion (S.tube (w, 0))) ≠ 0)
    (hv : mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, 0)) w (0, 1) -
      chordVectorField base w.2 (S.tube (w, 0)) ≠ 0) :
    Surjective (trineKleinHilbertResidualAction base χ S w C 0) := by
  intro z
  let frame := S.tube_frame w 0 (mem_ball_self S.radius_pos)
  obtain ⟨B, hB, hBv⟩ := exists_trineCayleyDirection_apply_eq (S.tube (w, 0)) C hC
    _ hv (frame.symm z)
  obtain ⟨Q, hQ⟩ := exists_trineKleinHilbertAmbientRead_eq_compatible χ
    (w.2, S.tube (w, 0)) hχ B hB
  refine ⟨Q, ?_⟩
  change frame (fderiv ℝ (compatibleCayleyFormula
    (show End from (J₀).toEndomorphism (S.tube (w, 0)))) C
    (trineKleinHilbertAmbientRead χ (w.2, S.tube (w, 0)) Q)
    (mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, 0)) w (0, 1) -
      chordVectorField base w.2 (S.tube (w, 0)))) = z
  rw [hQ, hBv]
  exact frame.apply_symm_apply z

end JainFirst.Pairwise.TrineAmbient
