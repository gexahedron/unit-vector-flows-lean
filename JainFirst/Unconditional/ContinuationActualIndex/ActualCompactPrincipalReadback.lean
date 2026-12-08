module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
public import JainFirst.Pairwise.HamiltonianImageContinuationChartCompactness
public import JainFirst.Unconditional.ContinuationActualIndex.CompactifiedFredholm
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients

/-! Read the actual compactified principal as a continuous family in
the literal physical fibre of one retained extension. The source clock
and physical center are unchanged on the full compactified square. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 Analysis Native.StripAnalysis
open JainFirst.Pairwise
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3900000

variable {E A X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

/-- A native center tube with its exact vertical physical readback has
the same compatible state principal over the compactified square,
including the whole prescribed frozen time paths. -/
theorem exists_actualCompactPrincipal_of_literalReadout
    (D : ContinuationData form) (hω : form.IsNondegenerate)
    (i : SmoothEmbedding I 𝓘(ℝ,A) ∞ M A)
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hNormalize : ContMDiffOn 𝓘(ℝ,A) I ∞ normalize U)
    (hiU : MapsTo i univ U) (hLeft : LeftInverse normalize i)
    (v : C(Square,M)) (χ : C(Square,X)) (clock : X → Point)
    (hClock : ContDiff ℝ ∞ clock) (readout : X × E → A)
    (hRead : ContDiff ℝ ∞ readout) (hAt : ∀ q, readout (χ q,0) = i (v q))
    (F : ∀ q, E ≃L[ℝ] TangentSpace I (v q))
    (hFrame : ∀ q w, vertical readout (χ q,0) w =
      mfderiv I 𝓘(ℝ,A) i (v q) (F q w))
    (σ : SymplecticForm E)
    (hForm : ∀ q, (hω.symplecticFormAt (v q)).transport (F q).symm.toLinearEquiv = σ)
    (hχ : ContDiffOn ℝ ∞ (χ ∘ continuationIndexCompactifiedPoint) closedStrip) :
    ∃ J : C(Square,AlmostComplexStructure E),
      (∀ q, σ.Compatible (J q)) ∧
      (∀ q, J q = (D.targetStructure (clock (χ q)) (v q)).transport (F q).symm.toLinearEquiv) ∧
      (∀ q, ∀ jet : Point →L[ℝ] X, ∀ a : HilbertParameters,
        principal readout clock (continuationSpatialAmbientStructure i normalize D.complexStructure)
          (a,(χ q,jet),0) = (J q).toLinearMap.toContinuousLinearMap) ∧
      ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)) closedStrip := by
  let J (q : Square) := (D.targetStructure (clock (χ q)) (v q)).transport (F q).symm.toLinearEquiv
  let Ja := continuationSpatialAmbientStructure i normalize D.complexStructure
  have hJ : ContDiffOn ℝ ∞ Ja (univ ×ˢ U) :=
    contDiffOn_continuationSpatialAmbientStructure i normalize D.complexStructure hU i.contMDiff hNormalize
  have hBp (q : Square) : Injective (vertical readout (χ q,0)) := by
    have hI := i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (v q)
    intro x y hxy
    rw [hFrame q x,hFrame q y] at hxy
    exact (F q).injective (hI hxy)
  have hValue (q : Square) (jet : Point →L[ℝ] X) (a : HilbertParameters) :
      principal readout clock Ja (a,(χ q,jet),0) =
        (J q).toLinearMap.toContinuousLinearMap := by
    let W := vertical readout (χ q,0)
    let di := mfderiv I 𝓘(ℝ,A) i (v q)
    let j := D.targetStructure (clock (χ q)) (v q)
    apply ContinuousLinearMap.ext
    intro z
    change cobordismFixedBoundary_smoothLeftInverse W (Ja (clock (χ q),readout (χ q,0)) (W z)) =
      (F q).symm (j (F q z))
    rw [hAt,show W z = di (F q z) from hFrame q z]
    have hA : Ja (clock (χ q),i (v q)) (di (F q z)) = di (j (F q z)) := by
      simpa only [Ja,di,j,ContinuationData.targetStructure_apply] using
        continuationSpatialAmbientStructure_apply_inclusion i normalize D.complexStructure
          hU i.contMDiff hNormalize hiU hLeft (clock (χ q)) (v q) (F q z)
    rw [hA]
    have hInv : W ((F q).symm (j (F q z))) = di (j (F q z)) := by
      change (vertical readout (χ q,0)) _ = _
      rw [hFrame,(F q).apply_symm_apply]
    rw [← hInv]
    exact cobordismFixedBoundary_smoothLeftInverse_left W (hBp q) _
  have hCoefficient := (contDiffOn_coefficients readout clock hRead hClock hJ
    (XH := (0 : (HilbertParameters × Point) × A → A)) contDiffOn_const).1
  let qArg (q : Square) : HilbertParameters × ((X × (Point →L[ℝ] X)) × E) := (0,(χ q,0),0)
  have hDomain (q : Square) :
      qArg q ∈ (univ ×ˢ domain readout U) := by
    refine ⟨mem_univ _, hBp q,?_⟩
    change readout (χ q,0) ∈ U
    rw [hAt]
    exact hiU (mem_univ _)
  have hArg : Continuous qArg :=
    continuous_const.prodMk ((χ.continuous.prodMk continuous_const).prodMk continuous_const)
  have hJc : Continuous J := AlmostComplexStructure.continuous_iff.mpr (by
    rw [← continuousOn_univ]
    exact (hCoefficient.continuousOn.comp hArg.continuousOn (fun q _ ↦ hDomain q)).congr
      (fun q _ ↦ (hValue q 0 0).symm))
  have hCompat (q : Square) : σ.Compatible (J q) := by
    let j := D.targetStructure (clock (χ q)) (v q)
    let Ωx := hω.symplecticFormAt (v q)
    have hK : Ωx.Compatible j := by
      refine (Ωx.compatible_iff j).2 ⟨(Ωx.invariant_iff j).2 ?_,D.tames_targetStructure hω _ _⟩
      intro x y
      simpa only [Ωx,j,SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
        ContinuationData.targetStructure_apply] using D.invariant (clock (χ q)) (v q) x y
    have hT := hK.transport (F q).symm.toLinearEquiv
    rwa [hForm q] at hT
  refine ⟨⟨J,hJc⟩,hCompat,fun _ ↦ rfl,hValue,?_⟩
  exact (hCoefficient.comp (contDiffOn_const.prodMk
    ((hχ.prodMk contDiffOn_const).prodMk contDiffOn_const)) (fun z _ ↦
    hDomain (continuationIndexCompactifiedPoint z))).congr
      (fun z _ ↦ (hValue (continuationIndexCompactifiedPoint z) 0 0).symm)

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.exists_actualCompactPrincipal_of_literalReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.exists_actualCompactPrincipal_of_literalReadout
