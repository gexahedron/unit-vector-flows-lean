module

public import JainFirst.Pairwise.TrineKleinHilbertAmbientAction
public import JainFirst.Pairwise.TrineKleinHilbertSpatialIdentification
public import JainFirst.Pairwise.TrineSpatialZeroRegularity
public import JainFirst.Native.NativeAmbientCompanionFamily
public import JainFirst.Analysis.FiniteCoefficientExtension
import all JainFirst.Native.NativeAmbientCompanionFamily
import all JainFirst.Native.NativeRelativeHilbertDerivative
import all JainFirst.Native.NativeKleinCayleyFields
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.NativeCompatibleCayleyFamily
import all JainFirst.Native.CompatibleCayleyTangentCoordinates
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Smooth physical companion actions

Continuity is established after the original physical frame is applied.
Each fixed ambient direction is realized by a genuine compatible scalar
family. Differentiating its smooth physical residual gives a smooth reading;
a finite ambient basis then reconstructs a smooth operator coefficient.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 Native.Slice.Block.F3
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I₃
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => Fin 3 → Vec3
local notation "End" => Fibre →L[ℝ] Fibre
local notation "AmbientEnd" => Ambient →L[ℝ] Ambient
local notation "Time" => ℝ × TrineProduct
local notation "Point" => ℝ × ℝ
local notation "Jets" => TrineSpatialJetFeatures
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

private def trineHilbertConstantField (χ : ℝ × Ambient → ℝ) (Q : AmbientEnd) :
    Fin 4 → ∀ q : Time, EndAt q.2 :=
  let C := constantAmbientCayleyShift trineProductForm J₀
    trineSpatialInclusion trineSpatialNormalize χ Q 1
  ![C, nativeEndPullback ambientAntipodeDiffeomorph C, nativeEndPullback swapLast C,
    nativeEndPullback ambientAntipodeDiffeomorph (nativeEndPullback swapLast C)]

private theorem trineHilbertConstantField_apply (χ : ℝ × Ambient → ℝ) (Q : AmbientEnd)
    (i : Fin 4) (q : Time) :
    trineHilbertConstantField χ Q i q = trineKleinHilbertAmbientCoefficient χ q i Q := by
  have hRaw (p : Time) : constantAmbientCayleyShift trineProductForm J₀
      trineSpatialInclusion trineSpatialNormalize χ Q 1 p =
        trineKleinHilbertAmbientRead χ p Q := by
    simp only [constantAmbientCayleyShift, one_mul, trineKleinHilbertAmbientRead,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      nativeCompatibleDirectionCLM_apply, spatialRestrictEndomorphismCLM_apply]
  let C := constantAmbientCayleyShift trineProductForm J₀
    trineSpatialInclusion trineSpatialNormalize χ Q 1
  have hPull (g : TrineProduct ≃ₘ⟮I₃, I₃⟯ TrineProduct)
      (Y : ∀ p : Time, EndAt p.2) (p : Time) :
      nativeEndPullback g Y p = trineKleinHilbertConjugate g p (Y (p.1, g p.2)) := by rfl
  fin_cases i
  · exact hRaw q
  · change nativeEndPullback ambientAntipodeDiffeomorph C q =
      trineKleinHilbertConjugate ambientAntipodeDiffeomorph q
        (trineKleinHilbertAmbientRead χ (q.1, ambientAntipode q.2) Q)
    rw [hPull]
    exact congrArg (trineKleinHilbertConjugate ambientAntipodeDiffeomorph q)
      (hRaw (q.1, ambientAntipode q.2))
  · change nativeEndPullback swapLast C q = trineKleinHilbertConjugate swapLast q
      (trineKleinHilbertAmbientRead χ (q.1, swapLast q.2) Q)
    rw [hPull]
    exact congrArg (trineKleinHilbertConjugate swapLast q) (hRaw (q.1, swapLast q.2))
  · change nativeEndPullback ambientAntipodeDiffeomorph (nativeEndPullback swapLast C) q =
      trineKleinHilbertConjugate ambientAntipodeDiffeomorph q
        (trineKleinHilbertConjugate swapLast (q.1, ambientAntipode q.2)
          (trineKleinHilbertAmbientRead χ (q.1, swapLast (ambientAntipode q.2)) Q))
    rw [hPull, hPull]
    exact congrArg (trineKleinHilbertConjugate ambientAntipodeDiffeomorph q)
      (congrArg (trineKleinHilbertConjugate swapLast (q.1, ambientAntipode q.2))
        (hRaw (q.1, swapLast (ambientAntipode q.2))))

private def TrineHilbertDirection (X : ∀ q : Time, EndAt q.2) : Prop :=
  (∀ q, (X q).toLinearMap ∈ ((hσ).symplecticFormAt q.2).compatibleTangentSpace
    ((J₀).almostComplexStructureAt q.2)) ∧
  ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
    (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (X q)) ∧
  ∀ q : Time, q.1 ∉ Icc (0 : ℝ) 1 → X q = 0

private theorem TrineHilbertDirection.pullback
    {X : ∀ q : Time, EndAt q.2} (hX : TrineHilbertDirection X)
    (g : NativeCompatibleInvolution trineProductForm J₀) :
    TrineHilbertDirection (nativeEndPullback g.map X) := by
  refine ⟨nativeEndPullback_mem_compatible hσ g X hX.1,
    contMDiff_nativeEndPullback g.map X hX.2.1, ?_⟩
  intro q hq
  exact nativeEndPullback_eq_zero g.map X q (hX.2.2 (q.1, g.map q.2) hq)

private theorem trineHilbertConstantField_direction
    (χ : ℝ × Ambient → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hOff : ∀ q : Time, q.1 ∉ Icc (0 : ℝ) 1 → χ (q.1, trineSpatialInclusion q.2) = 0)
    (Q : AmbientEnd) (i : Fin 4) : TrineHilbertDirection (trineHilbertConstantField χ Q i) := by
  let C := constantAmbientCayleyShift trineProductForm J₀
    trineSpatialInclusion trineSpatialNormalize χ Q 1
  have hC : TrineHilbertDirection C := by
    refine ⟨?_, ?_, ?_⟩
    · intro q
      exact nativeCompatibleDirection_mem trineProductForm J₀ hσ
        triangleProductStructure_compatible.invariant q.2 _
    · exact (contMDiff_constantAmbientCayleyShift trineProductForm hσ J₀
        trineSpatialInclusion trineSpatialNormalize (sphereProductAmbientOpen (Fin 3)).isOpen
        contMDiff_trineSpatialInclusion contMDiffOn_trineSpatialNormalize
        (fun p _ ↦ trineSpatialInclusion_mem_ambientOpen p) trineSpatialNormalize_inclusion
        χ hχ Q).comp (contMDiff_id.prodMk (contMDiff_const (c := (1 : ℝ))))
    · intro q hq
      exact constantAmbientCayleyShift_eq_zero trineProductForm J₀
        trineSpatialInclusion trineSpatialNormalize χ Q 1 q (by rw [hOff q hq, mul_zero])
  fin_cases i
  · exact hC
  · exact hC.pullback trineAntipodalCayleyInvolution
  · exact hC.pullback trineSwapCayleyInvolution
  · exact (hC.pullback trineSwapCayleyInvolution).pullback trineAntipodalCayleyInvolution

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ}
  (S : SpatialStripTube I₃ (M := TrineProduct) δ
    (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
  (hTube : S.compactTube = trineSpatialCompactTube u.map T)

include hTube in
private theorem exists_trineHilbert_smoothDirectionReading
    (C₀ X : ∀ q : Time, EndAt q.2)
    (hC₀ : ∀ q, (C₀ q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleCayleyBall ((J₀).almostComplexStructureAt q.2))
    (hSmooth₀ : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (C₀ q)))
    (hX : TrineHilbertDirection X) :
    ∃ f : Point → Fibre, ContDiffOn ℝ ∞ f closedStrip ∧
      EqOn f (fun w ↦ trineKleinHilbertResidualRead D S w (C₀ (w.2, S.tube (w, 0)))
        (X (w.2, S.tube (w, 0)))) openStrip := by
  obtain ⟨r, hr, P, hHP, hPSmooth, hP⟩ :=
    exists_nativeCayleyDirectionFamily hσ triangleProductStructure_compatible.compatibleAt
      D C₀ X hC₀ hSmooth₀ hX.1 hX.2.1 hX.2.2
  obtain ⟨d, hd⟩ := surjective_fderiv_univBall (P := ℝ) hr (0 : ℝ) 1
  let O : Set (ℝ × (Jets × Fibre)) := univ ×ˢ
    (trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain u.map)
  let F (p : ℝ × (Jets × Fibre)) := trineSpatialResidualZeroth u.map (P p.1) p.2
  let jet (w : Point) : Jets × Fibre := (trineSpatialResidualJetAt u.map T w, 0)
  have hO : IsOpen O := isOpen_univ.prod ((isOpen_trineSpatialResidualDomain u.map).preimage
    (contDiff_trineSpatialResidualPrimary (n := ∞)).continuous)
  have hF : ContDiffOn ℝ ∞ F O :=
    contDiffOn_trineSpatialResidualZeroth_family u.map P D hHP hPSmooth
  have hMem (w : Point) (_hw : w ∈ closedStrip) : (0, jet w) ∈ O :=
    ⟨mem_univ _, trineSpatialResidualDomain_mem_of_tube u T S hTube w 0
      (mem_ball_self S.radius_pos)⟩
  let f (w : Point) := fderiv ℝ F (0, jet w) (d, 0)
  refine ⟨f, ?_, ?_⟩
  · have hFeatures := contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth
    have hJet := hFeatures.prodMk
      (((hFeatures.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp)).clm_apply
        (contDiffOn_const (c := ((1, 0) : Point)))).prodMk
        ((hFeatures.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp)).clm_apply
          (contDiffOn_const (c := ((0, 1) : Point)))))
    have hj : ContDiffOn ℝ ∞ (fun w : Point ↦ ((0 : ℝ), jet w)) closedStrip :=
      contDiffOn_const.prodMk (hJet.prodMk contDiffOn_const)
    exact ((hF.fderiv_of_isOpen hO (by simp)).comp hj hMem).clm_apply contDiffOn_const
  · intro w hw
    have hf : DifferentiableAt ℝ F (0, jet w) :=
      (hF.contDiffAt (hO.mem_nhds (hMem w (Ioo_subset_Icc_self hw)))).differentiableAt (by simp)
    have htr : HasFDerivAt (fun b : ℝ ↦ (b, jet w))
        (ContinuousLinearMap.inl ℝ ℝ (Jets × Fibre)) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const (jet w) 0)
    have hderiv := DFunLike.congr_fun (hf.hasFDerivAt.comp 0 htr).fderiv d
    change fderiv ℝ (fun b : ℝ ↦ F (b, jet w)) 0 d = f w at hderiv
    have hEq : (fun b : ℝ ↦ F (b, jet w)) =
        fun b ↦ S.pairZerothResidualInFrame (P b) w 0 := by
      funext b
      exact trineSpatialResidualZeroth_eq_otherPair u T S hTube (P b) w hw 0
        (mem_ball_self S.radius_pos)
        (trineSpatialResidualDomain_mem_of_tube u T S hTube w 0 (mem_ball_self S.radius_pos))
    rw [← hderiv, hEq]
    let y := S.tube (w, 0)
    let v : Fibre := mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, 0)) w (0, 1) -
      chordVectorField D w.2 y
    let ds : Fibre := mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, 0)) w (1, 0)
    let frame : Fibre ≃L[ℝ] Fibre := S.tube_frame w 0 (mem_ball_self S.radius_pos)
    let Jp (b : ℝ) : End := (P b).complexStructure.tangentEndomorphism (w.2, y)
    have hPhysical : (fun b ↦ S.pairZerothResidualInFrame (P b) w 0) =
        fun b ↦ frame (ds + Jp b v) := by
      funext b
      simp only [SpatialStripTube.pairZerothResidualInFrame,
        dite_eq_left (mem_ball_self S.radius_pos), hHP b]
      rfl
    obtain ⟨hDiff, hDeriv⟩ := fderiv_nativeCayleyDirection_family hσ (w.2, y)
      (C₀ (w.2, y)) (X (w.2, y)) (hC₀ (w.2, y)) d hd P
      (fun b ↦ by simpa only [compatibleCayleyFormula] using (hP b (w.2, y)).2)
    have hEval := (ContinuousLinearMap.apply ℝ Fibre v).hasFDerivAt.comp 0 hDiff.hasFDerivAt
    have hD := frame.toContinuousLinearMap.hasFDerivAt.comp 0 (hEval.const_add ds)
    rw [hPhysical]
    have he := DFunLike.congr_fun hD.fderiv d
    change fderiv ℝ (fun b ↦ frame (ds + Jp b v)) 0 d = frame (fderiv ℝ Jp 0 d v) at he
    rw [he, hDeriv]
    rfl

include hTube in
/-- Each actual framed companion action has a smooth closed-strip
representative. No continuity of unframed tangent-model matrices is assumed. -/
theorem exists_trineKleinHilbert_smoothAmbientActions
    (C₀ : ∀ q : Time, EndAt q.2)
    (hC₀ : ∀ q, (C₀ q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleCayleyBall ((J₀).almostComplexStructureAt q.2))
    (hSmooth₀ : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (C₀ q)))
    (χ : ℝ × Ambient → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hOff : ∀ q : Time, q.1 ∉ Icc (0 : ℝ) 1 → χ (q.1, trineSpatialInclusion q.2) = 0) :
    ∃ R : Fin 4 → Point → AmbientEnd →L[ℝ] Fibre,
      (∀ i, ContDiffOn ℝ ∞ (R i) closedStrip) ∧
      ∀ i, EqOn (R i)
        (fun w ↦ trineKleinHilbertResidualAction D χ S w (C₀ (w.2, S.tube (w, 0))) i) openStrip := by
  have hOne (i : Fin 4) : ∃ R : Point → AmbientEnd →L[ℝ] Fibre,
      ContDiffOn ℝ ∞ R closedStrip ∧
      EqOn R (fun w ↦ trineKleinHilbertResidualAction D χ S w
        (C₀ (w.2, S.tube (w, 0))) i) openStrip := by
    apply exists_smoothOperator_extension_of_smooth_readings
    intro Q
    obtain ⟨f, hf, he⟩ := exists_trineHilbert_smoothDirectionReading u T S hTube C₀
      (trineHilbertConstantField χ Q i) hC₀ hSmooth₀
      (trineHilbertConstantField_direction χ hχ hOff Q i)
    refine ⟨f, hf, fun w hw ↦ (he hw).trans ?_⟩
    exact congrArg (trineKleinHilbertResidualRead D S w
      (show End from C₀ (w.2, S.tube (w, 0))))
      (trineHilbertConstantField_apply χ Q i (w.2, S.tube (w, 0)))
  choose R hR hEq using hOne
  exact ⟨R, hR, hEq⟩

/-- The actual affine symmetric coefficient remains a smooth native field
at every Hilbert parameter. -/
theorem contMDiff_trineKleinHilbertAffineCoefficient
    (C₀ : ∀ q : Time, EndAt q.2)
    (hSmooth₀ : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (C₀ q)))
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (b : HilbertParameters) :
    ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2
        (C₀ q + trineKleinHilbertCoefficient K χ b q)) := by
  have hRaw := contMDiff_nativeRelativeHilbertCoefficient trineProductForm hσ J₀
    trineSpatialInclusion trineSpatialNormalize
    (sphereProductAmbientOpen (Fin 3)).isOpen contMDiff_trineSpatialInclusion
    contMDiffOn_trineSpatialNormalize (fun p _ ↦ trineSpatialInclusion_mem_ambientOpen p)
    trineSpatialNormalize_inclusion K χ hχ
  have hKlein := contMDiff_nativeKleinSum_parameter ambientAntipodeDiffeomorph swapLast
    (nativeRelativeHilbertCoefficient trineProductForm J₀
      trineSpatialInclusion trineSpatialNormalize K χ) hRaw
  exact hSmooth₀.add_sectionAlong
    (hKlein.comp ((contMDiff_const (c := b)).prodMk contMDiff_id))

include hTube in
/-- Smooth representatives are available for the literal current
coefficient of the original symmetric Hilbert family, not a substituted
parameter family. Scalar companion families are used only to prove the
smoothness of its fixed ambient readings. -/
theorem exists_trineKleinHilbert_currentSmoothAmbientActions
    (C₀ : ∀ q : Time, EndAt q.2)
    (hSmooth₀ : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (C₀ q)))
    (K : Compacts (ℝ × Ambient)) (χ : ℝ × Ambient → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hOff : ∀ q : Time, q.1 ∉ Icc (0 : ℝ) 1 → χ (q.1, trineSpatialInclusion q.2) = 0)
    (b : HilbertParameters)
    (hValid : ∀ q, (C₀ q + trineKleinHilbertCoefficient K χ b q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleCayleyBall ((J₀).almostComplexStructureAt q.2)) :
    ∃ R : Fin 4 → Point → AmbientEnd →L[ℝ] Fibre,
      (∀ i, ContDiffOn ℝ ∞ (R i) closedStrip) ∧
      ∀ i, EqOn (R i)
        (fun w ↦ trineKleinHilbertResidualAction D χ S w
          (C₀ (w.2, S.tube (w, 0)) +
            trineKleinHilbertCoefficient K χ b (w.2, S.tube (w, 0))) i) openStrip :=
  exists_trineKleinHilbert_smoothAmbientActions u T S hTube
    (fun q ↦ C₀ q + trineKleinHilbertCoefficient K χ b q) hValid
    (contMDiff_trineKleinHilbertAffineCoefficient C₀ hSmooth₀ K χ hχ b) χ hχ hOff

end JainFirst.Pairwise.TrineAmbient
