module

public import JainFirst.Native.NativeKleinHilbertDerivative
public import JainFirst.Pairwise.TrineKleinHilbertFamily
public import JainFirst.Pairwise.TrineKleinParameterDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.TrineKleinHilbertFamily

/-!
# Actual parameter derivatives of the symmetric trine family

The derivative formulas apply to the exact family constructed by
`exists_trineKleinHilbertFamily`, at every parameter. They retain the same
Hamiltonian, native tube, reference coefficient and four-companion sum.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions Manifold

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Time" => ℝ × TrineProduct
local notation "Point" => ℝ × ℝ
local notation "Ambient" => Fin 3 → Vec3
local notation "End" => TrineArcFibre →L[ℝ] TrineArcFibre
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "Λ" => HilbertParameters

/-- The literal symmetric coefficient as one continuous linear Hilbert map. -/
def trineKleinHilbertCoefficientCLM
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (q : Time) : Λ →L[ℝ] End :=
  nativeKleinParameterCLM ambientAntipodeDiffeomorph swapLast
    (nativeRelativeHilbertCoefficientCLM trineProductForm J₀
      trineSpatialInclusion trineSpatialNormalize K χ) q

theorem trineKleinHilbertCoefficientCLM_apply
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (q : Time) (b : Λ) :
    trineKleinHilbertCoefficientCLM K χ q b = trineKleinHilbertCoefficient K χ b q := by
  unfold trineKleinHilbertCoefficientCLM
  rw [nativeKleinParameterCLM_apply]
  simp only [nativeRelativeHilbertCoefficientCLM_apply]
  rfl

/-- The constructed family's exact coefficient formula determines its
parameter derivative everywhere, with no restriction to the zero parameter. -/
theorem fderiv_trineKleinHilbertFamily
    (C₀ : ∀ q : Time, EndAt q.2)
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (r : ℝ)
    (pair : Λ → StripData trineProductForm)
    (hCoeff : ∀ (b : Λ) (q : Time),
      (fun C : EndAt q.2 ↦
        C.toLinearMap ∈ ((hσ).symplecticFormAt q.2).compatibleCayleyBall
          ((J₀).almostComplexStructureAt q.2) ∧
        (pair b).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2) C)
        (C₀ q + trineKleinHilbertCoefficient K χ
          ((OpenPartialHomeomorph.univBall (0 : Λ) r) b) q))
    (b a : Λ) (q : Time) :
    let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
    let C : EndAt q.2 := C₀ q + trineKleinHilbertCoefficient K χ (θ b) q
    let J' (v : Λ) : End := (pair v).complexStructure.tangentEndomorphism q
    DifferentiableAt ℝ J' b ∧ fderiv ℝ J' b a =
      fderiv ℝ (compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2)) C
        (trineKleinHilbertCoefficient K χ (fderiv ℝ θ b a) q) := by
  simpa only [trineKleinHilbertCoefficientCLM_apply] using
    fderiv_nativeCayleyParameterFamily trineProductForm hσ J₀ C₀
      (trineKleinHilbertCoefficientCLM K χ) r pair q
        (fun a ↦ by simpa only [trineKleinHilbertCoefficientCLM_apply] using (hCoeff a q).1)
        (fun a ↦ by simpa only [trineKleinHilbertCoefficientCLM_apply] using (hCoeff a q).2) b a

/-- The parameter derivative of the literal physical tube residual is the
original frame applied to the same Cayley derivative and transverse velocity. -/
theorem fderiv_trineKleinHilbert_pairZerothResidual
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
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ TrineArcFibre}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes) (w : Point) (b a : Λ) :
    let y := S.tube (w, 0)
    let v := mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, 0)) w (0, 1) -
      chordVectorField base w.2 y
    let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
    let C : EndAt y := C₀ (w.2, y) + trineKleinHilbertCoefficient K χ (θ b) (w.2, y)
    DifferentiableAt ℝ (fun param ↦ S.pairZerothResidualInFrame (pair param) w 0) b ∧
      fderiv ℝ (fun param ↦ S.pairZerothResidualInFrame (pair param) w 0) b a =
        S.tube_frame w 0 (mem_ball_self S.radius_pos)
          (fderiv ℝ (compatibleCayleyFormula (show End from (J₀).toEndomorphism y)) C
            (trineKleinHilbertCoefficient K χ (fderiv ℝ θ b a) (w.2, y)) v) := by
  let y := S.tube (w, 0)
  let v : TrineArcFibre := mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, 0)) w (0, 1) -
    chordVectorField base w.2 y
  let ds : TrineArcFibre := mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, 0)) w (1, 0)
  let frame : TrineArcFibre ≃L[ℝ] TrineArcFibre := S.tube_frame w 0 (mem_ball_self S.radius_pos)
  let Jp (param : Λ) : End := (pair param).complexStructure.tangentEndomorphism (w.2, y)
  have hEq : (fun param ↦ S.pairZerothResidualInFrame (pair param) w 0) =
      fun param ↦ frame (ds + Jp param v) := by
    funext param
    simp only [SpatialStripTube.pairZerothResidualInFrame,
      dite_eq_left (mem_ball_self S.radius_pos), hH param]
    rfl
  obtain ⟨hJp, hJd⟩ := fderiv_trineKleinHilbertFamily C₀ K χ r pair hCoeff b a (w.2, y)
  have hEval := (ContinuousLinearMap.apply ℝ TrineArcFibre v).hasFDerivAt.comp b hJp.hasFDerivAt
  have hD := frame.toContinuousLinearMap.hasFDerivAt.comp b (hEval.const_add ds)
  rw [hEq]
  refine ⟨hD.differentiableAt, ?_⟩
  have he := DFunLike.congr_fun hD.fderiv a
  change fderiv ℝ (fun param ↦ frame (ds + Jp param v)) b a =
    frame (fderiv ℝ Jp b a v) at he
  exact he.trans (congrArg (fun A : End ↦ frame (A v)) hJd)

end JainFirst.Pairwise.TrineAmbient
