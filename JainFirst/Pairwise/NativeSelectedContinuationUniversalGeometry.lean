module

public import JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
public import JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout
public import JainFirst.Native.StripAnalysis.WeightedComplexTests
import all JainFirst.StripComplexRealization
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

/-!
# Intrinsic coefficients and frame of the retained continuation tube

The original spatial tube has smooth principal and zeroth coefficients on
its full interior displacement region.  An ambient inclusion and a smooth
left inverse are used only to prove that fact: neither the tube, its moving
trace planes, its weight nor its coefficients are replaced.  The same
ambient fibre derivative also proves continuity of the original inverse
frame on intrinsic tangent fields.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Native.StripAnalysis JainFirst.UREG

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Ω" => openComplexStrip

variable {E A H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

variable (S : SpatialStripTube I (M := M) δ planes)

/-- The interior region is the original tube radius, without shrinking it. -/
def continuationInteriorRegion : Set (Point × E) := openStrip ×ˢ ball 0 S.radius

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem isOpen_continuationInteriorRegion : IsOpen S.continuationInteriorRegion :=
  (isOpen_Ioo.preimage continuous_snd).prod isOpen_ball

variable (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)

/-- The physical inclusion of the unchanged original tube. -/
def continuationAmbientTube (p : Point × E) : A := i (S.tube p)

/-- The actual ambient derivative in the displacement variable. -/
def continuationAmbientVertical (p : Point × E) : E →L[ℝ] A :=
  (fderiv ℝ (S.continuationAmbientTube i) p).comp (ContinuousLinearMap.inr ℝ Point E)

/-- The actual ambient derivative in both source variables. -/
def continuationAmbientHorizontal (p : Point × E) : Point →L[ℝ] A :=
  (fderiv ℝ (S.continuationAmbientTube i) p).comp (ContinuousLinearMap.inl ℝ Point E)

/-- The Gram left inverse reads the original tube frame; it is not a new frame. -/
def continuationAmbientReadback (p : Point × E) : A →L[ℝ] E :=
  cobordismFixedBoundary_smoothLeftInverse (S.continuationAmbientVertical i p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [IsManifold I ∞ M] in
theorem contDiffOn_continuationAmbientTube :
    ContDiffOn ℝ ∞ (S.continuationAmbientTube i) S.continuationInteriorRegion :=
  (i.contMDiff.comp_contMDiffOn S.tube_smooth).contDiffOn.mono
    (prod_mono (fun _ hz ↦ Ioo_subset_Icc_self hz) subset_rfl)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [IsManifold I ∞ M] in
theorem contDiffOn_continuationAmbientVertical :
    ContDiffOn ℝ ∞ (S.continuationAmbientVertical i) S.continuationInteriorRegion :=
  ((S.contDiffOn_continuationAmbientTube i).fderiv_of_isOpen
    S.isOpen_continuationInteriorRegion (by simp)).clm_comp contDiffOn_const

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [IsManifold I ∞ M] in
theorem contDiffOn_continuationAmbientHorizontal :
    ContDiffOn ℝ ∞ (S.continuationAmbientHorizontal i) S.continuationInteriorRegion :=
  ((S.contDiffOn_continuationAmbientTube i).fderiv_of_isOpen
    S.isOpen_continuationInteriorRegion (by simp)).clm_comp contDiffOn_const

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem continuationTube_mdifferentiableAt {z : Point} {x : E}
    (hz : z ∈ openStrip) (hx : x ∈ ball 0 S.radius) :
    MDifferentiableAt 𝓘(ℝ, Point × E) I S.tube (z, x) := by
  have hOpen : IsOpen (openStrip ×ˢ ball (0 : E) S.radius) :=
    (isOpen_Ioo.preimage continuous_snd).prod isOpen_ball
  have hStrip : openStrip ⊆ closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point × E) I ∞ S.tube
      (openStrip ×ˢ ball 0 S.radius) :=
    S.tube_smooth.mono (prod_mono hStrip subset_rfl)
  exact ((hSmooth (z, x) ⟨hz, hx⟩).contMDiffAt (hOpen.mem_nhds ⟨hz, hx⟩)).mdifferentiableAt
    (by simp)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [IsManifold I ∞ M] in
/-- Exact ambient vertical derivative in the original fibre frame. -/
theorem continuationAmbientVertical_apply {z : Point} {x : E}
    (hz : z ∈ openStrip) (hx : x ∈ ball 0 S.radius) (v : E) :
    S.continuationAmbientVertical i (z, x) v =
      mfderiv I 𝓘(ℝ, A) i (S.tube (z, x)) ((S.tube_frame z x hx).symm v) := by
  have hInsert : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Point × E) ∞ (fun y : E ↦ (z, y)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hTube := (S.continuationTube_mdifferentiableAt hz hx).comp x
    (hInsert.mdifferentiableAt (by simp))
  have hAmbient : DifferentiableAt ℝ (S.continuationAmbientTube i) (z, x) :=
    ((S.contDiffOn_continuationAmbientTube i).contDiffAt
      (S.isOpen_continuationInteriorRegion.mem_nhds
        (show (z, x) ∈ S.continuationInteriorRegion from ⟨hz, hx⟩))).differentiableAt (by simp)
  have hPartial := hAmbient.hasFDerivAt.comp x (hasFDerivAt_prodMk_right z x)
  have hComp := mfderiv_comp x (i.contMDiff.mdifferentiableAt (by simp)) hTube
  rw [mfderiv_eq_fderiv] at hComp
  have hEq : S.continuationAmbientVertical i (z, x) =
      (mfderiv I 𝓘(ℝ, A) i (S.tube (z, x))).comp
        (mfderiv 𝓘(ℝ, E) I (fun y ↦ S.tube (z, y)) x) :=
    hPartial.fderiv.symm.trans hComp
  exact (DFunLike.congr_fun hEq v).trans
    (congrArg (fun w : TangentSpace I (S.tube (z, x)) ↦
      (mfderiv I 𝓘(ℝ, A) i (S.tube (z, x)) w : A))
      (S.tube_frame_symm z x hx v).symm)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [IsManifold I ∞ M] in
/-- Exact horizontal derivative includes the genuine moving tube terms. -/
theorem continuationAmbientHorizontal_apply {z : Point} {x : E}
    (hz : z ∈ openStrip) (hx : x ∈ ball 0 S.radius) (v : Point) :
    S.continuationAmbientHorizontal i (z, x) v =
      mfderiv I 𝓘(ℝ, A) i (S.tube (z, x))
        (mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z v) := by
  have hInsert : ContMDiff 𝓘(ℝ, Point) 𝓘(ℝ, Point × E) ∞ (fun w : Point ↦ (w, x)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hTube := (S.continuationTube_mdifferentiableAt hz hx).comp z
    (hInsert.mdifferentiableAt (by simp))
  have hAmbient : DifferentiableAt ℝ (S.continuationAmbientTube i) (z, x) :=
    ((S.contDiffOn_continuationAmbientTube i).contDiffAt
      (S.isOpen_continuationInteriorRegion.mem_nhds
        (show (z, x) ∈ S.continuationInteriorRegion from ⟨hz, hx⟩))).differentiableAt (by simp)
  have hPartial := hAmbient.hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z x)
  have hComp := mfderiv_comp z (i.contMDiff.mdifferentiableAt (by simp)) hTube
  rw [mfderiv_eq_fderiv] at hComp
  exact DFunLike.congr_fun (hPartial.fderiv.symm.trans hComp) v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [IsManifold I ∞ M] in
theorem injective_continuationAmbientVertical {z : Point} {x : E}
    (hz : z ∈ openStrip) (hx : x ∈ ball 0 S.radius) :
    Injective (S.continuationAmbientVertical i (z, x)) := by
  intro v w h
  rw [S.continuationAmbientVertical_apply i hz hx v,
    S.continuationAmbientVertical_apply i hz hx w] at h
  exact (S.tube_frame z x hx).symm.injective
    (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (S.tube (z, x)) h)

omit [IsManifold I ∞ M] in
theorem contDiffOn_continuationAmbientReadback :
    ContDiffOn ℝ ∞ (S.continuationAmbientReadback i) S.continuationInteriorRegion :=
  contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
    (S.contDiffOn_continuationAmbientVertical i)
    (fun _ hp ↦ S.injective_continuationAmbientVertical i hp.1 hp.2)

omit [IsManifold I ∞ M] in
/-- Reading a physical tangent vector with the Gram inverse gives the literal
original frame. -/
theorem continuationAmbientReadback_apply {z : Point} {x : E}
    (hz : z ∈ openStrip) (hx : x ∈ ball 0 S.radius)
    (v : TangentSpace I (S.tube (z, x))) :
    S.continuationAmbientReadback i (z, x)
      (mfderiv I 𝓘(ℝ, A) i (S.tube (z, x)) v) = S.tube_frame z x hx v := by
  have he := S.continuationAmbientVertical_apply i hz hx (S.tube_frame z x hx v)
  rw [ContinuousLinearEquiv.symm_apply_apply] at he
  rw [← he]
  exact cobordismFixedBoundary_smoothLeftInverse_left _
    (S.injective_continuationAmbientVertical i hz hx) _

variable (D : ContinuationData form)

omit [FiniteDimensional ℝ E] in
/-- The actual continuation principal squares to minus identity at every
point of the original displacement region, before any regularity hypothesis. -/
theorem continuationPrincipalInFrame_square {z : Point} {x : E}
    (hx : x ∈ ball 0 S.radius) :
    (S.continuationPrincipalInFrame D z x).comp (S.continuationPrincipalInFrame D z x) =
      -ContinuousLinearMap.id ℝ E := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  simp only [continuationPrincipalInFrame, dite_eq_left hx, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, neg_apply, ContinuousLinearMap.id_apply]
  have hJ := D.complexStructure.tangentEndomorphism_apply_apply
    (z, S.tube (z, x)) ((S.tube_frame z x hx).symm v)
  calc
    _ = S.tube_frame z x hx (-((S.tube_frame z x hx).symm v)) :=
      congrArg (fun w : TangentSpace I (S.tube (z, x)) ↦ S.tube_frame z x hx w) hJ
    _ = -v := by rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]

private theorem continuationCoefficients_ambient_formula
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    {z : Point} {x : E} (hz : z ∈ openStrip) (hx : x ∈ ball 0 S.radius) :
    let p : Point × E := (z, x)
    let d : Point × A := (z, S.continuationAmbientTube i p)
    let J := continuationSpatialAmbientStructure i normalize D.complexStructure
    let XH := continuationSpatialAmbientHamiltonian (form := form) i normalize D.hamiltonian
    S.continuationPrincipalInFrame D z x =
        (S.continuationAmbientReadback i p).comp ((J d).comp (S.continuationAmbientVertical i p)) ∧
      S.continuationZerothResidualInFrame D z x =
        S.continuationAmbientReadback i p
          (S.continuationAmbientHorizontal i p (1, 0) +
            J d (S.continuationAmbientHorizontal i p (0, 1) - XH d)) := by
  classical
  dsimp only
  let e := S.tube_frame z x hx
  let y := S.tube (z, x)
  let di : E →L[ℝ] A := mfderiv I 𝓘(ℝ, A) i y
  have hJ (v : TangentSpace I y) :
      continuationSpatialAmbientStructure i normalize D.complexStructure (z, i y) (di v) =
        di (D.complexStructure.tangentEndomorphism (z, y) v) :=
    continuationSpatialAmbientStructure_apply_inclusion i normalize D.complexStructure
      hU i.contMDiff hN hdom hleft z y v
  have hX : continuationSpatialAmbientHamiltonian (form := form)
      i normalize D.hamiltonian (z, i y) =
        di (form.hamiltonianVectorField (fun q ↦ D.hamiltonian (z, q)) y) :=
    continuationSpatialAmbientHamiltonian_apply_inclusion (form := form)
      i normalize D.hamiltonian hleft z y
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    simp only [continuationPrincipalInFrame, dite_eq_left hx, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [S.continuationAmbientVertical_apply i hz hx v]
    change e (D.complexStructure.tangentEndomorphism (z, y) (e.symm v)) =
      S.continuationAmbientReadback i (z, x)
        (continuationSpatialAmbientStructure i normalize D.complexStructure (z, i y) (di (e.symm v)))
    rw [hJ]
    exact (S.continuationAmbientReadback_apply i hz hx
      (D.complexStructure.tangentEndomorphism (z, y) (e.symm v))).symm
  · simp only [continuationZerothResidualInFrame, dite_eq_left hx]
    rw [S.continuationAmbientHorizontal_apply i hz hx (1, 0),
      S.continuationAmbientHorizontal_apply i hz hx (0, 1)]
    change e _ = S.continuationAmbientReadback i (z, x)
      (di _ + continuationSpatialAmbientStructure i normalize D.complexStructure (z, i y)
        (di _ - continuationSpatialAmbientHamiltonian (form := form) i normalize D.hamiltonian (z, i y)))
    rw [hX, ← map_sub, hJ, ← map_add]
    exact (S.continuationAmbientReadback_apply i hz hx _).symm

include i in
/-- Smoothness of the literal original principal and zeroth continuation
coefficients. The ambient retraction is constructed from the inclusion;
no extra regularity, comparison operator or new physical tube is assumed. -/
theorem contDiffOn_continuationCoefficients [I.Boundaryless]
    (hω : form.IsNondegenerate) :
    ContDiffOn ℝ ∞ (fun p : Point × E ↦ S.continuationPrincipalInFrame D p.1 p.2)
        S.continuationInteriorRegion ∧
      ContDiffOn ℝ ∞ (fun p : Point × E ↦ S.continuationZerothResidualInFrame D p.1 p.2)
        S.continuationInteriorRegion := by
  let _ : Nonempty M := ⟨S.tube ((0, 0), 0)⟩
  obtain ⟨U, hU, hRange, _, normalize, hN, hleft⟩ :=
    i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  have hdom : MapsTo i univ U := fun p _ ↦ hRange (mem_range_self p)
  let J := continuationSpatialAmbientStructure i normalize D.complexStructure
  let XH := continuationSpatialAmbientHamiltonian (form := form) i normalize D.hamiltonian
  let d (p : Point × E) : Point × A := (p.1, S.continuationAmbientTube i p)
  have hd : ContDiffOn ℝ ∞ d S.continuationInteriorRegion :=
    contDiffOn_fst.prodMk (S.contDiffOn_continuationAmbientTube i)
  have hdU : MapsTo d S.continuationInteriorRegion (univ ×ˢ U) :=
    fun _ _ ↦ ⟨mem_univ _, hdom (mem_univ _)⟩
  have hJ : ContDiffOn ℝ ∞ (fun p ↦ J (d p)) S.continuationInteriorRegion :=
    (contDiffOn_continuationSpatialAmbientStructure i normalize D.complexStructure hU i.contMDiff hN).comp hd hdU
  have hX : ContDiffOn ℝ ∞ (fun p ↦ XH (d p)) S.continuationInteriorRegion :=
    (contDiffOn_continuationSpatialAmbientHamiltonian (form := form)
      i normalize hω i.contMDiff hN D.hamiltonian).comp hd hdU
  have hP := (S.contDiffOn_continuationAmbientReadback i).clm_comp
    (hJ.clm_comp (S.contDiffOn_continuationAmbientVertical i))
  have hZ := (S.contDiffOn_continuationAmbientReadback i).clm_apply
    (((S.contDiffOn_continuationAmbientHorizontal i).clm_apply
      (contDiffOn_const (c := ((1, 0) : Point)))).add
      (hJ.clm_apply (((S.contDiffOn_continuationAmbientHorizontal i).clm_apply
        (contDiffOn_const (c := ((0, 1) : Point)))).sub hX)))
  refine ⟨hP.congr (fun _ hp ↦ ?_), hZ.congr (fun _ hp ↦ ?_)⟩
  · exact (S.continuationCoefficients_ambient_formula i D normalize hU hN hdom hleft hp.1 hp.2).1
  · exact (S.continuationCoefficients_ambient_formula i D normalize hU hN hdom hleft hp.1 hp.2).2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem continuation_frame_zero_eq {z : Point} (hz : z ∈ openStrip) :
    (S.frame 0 z : E ≃L[ℝ] E) = S.tube_frame z 0 (mem_ball_self S.radius_pos) := by
  classical
  have hclosed : z ∈ closedStrip := Ioo_subset_Icc_self hz
  let F (q : E) : E ≃L[ℝ] E :=
    if h : q ∈ ball 0 S.radius then S.tube_frame z q h else ContinuousLinearEquiv.refl ℝ E
  have hF (q : E) (hq : q ∈ ball 0 S.radius) :
      F q = (S.tube_frame z q hq : E ≃L[ℝ] E) := by
    simp only [F, dite_eq_left hq]
  have hValue : S.value 0 ⟨z, hclosed⟩ = (0 : E) :=
    DFunLike.congr_fun (_root_.map_zero S.value) ⟨z, hclosed⟩
  calc
    (S.frame 0 z : E ≃L[ℝ] E) = F (S.value 0 ⟨z, hclosed⟩) :=
      (S.frame_eq_tubeFrame S.zero_mem_region hclosed).trans
        (hF _ (S.value_ball S.zero_mem_region _)).symm
    _ = F 0 := congrArg F hValue
    _ = _ := hF 0 (mem_ball_self S.radius_pos)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem continuation_stripMap_zero_eq (z : Point) :
    stripMap (S.map 0) z = S.tube (z, 0) :=
  (S.map_zero (stripParameter z.1, chordParameter z.2)).trans (S.compactTube_pullback z 0)

include i in
/-- The original inverse frame, at the same original center, preserves
continuity of intrinsic tangent fields on the complex interior strip. -/
theorem continuousOn_frame_zero_complex
    (v : (z : ℂ) → TangentSpace I (stripMap (S.map 0) (Complex.equivRealProdCLM z)))
    (hv : ContinuousOn (fun z ↦
      (⟨stripMap (S.map 0) (Complex.equivRealProdCLM z), v z⟩ : TangentBundle I M)) Ω) :
    ContinuousOn (fun z ↦ S.frame 0 (Complex.equivRealProdCLM z) (v z)) Ω := by
  let ρ := Complex.equivRealProdCLM
  let e (z : ℂ) : Point × E := (ρ z, 0)
  have he : ContDiff ℝ ∞ e := ρ.contDiff.prodMk contDiff_const
  have heD : MapsTo e (Ω : Set ℂ) S.continuationInteriorRegion :=
    fun _ hz ↦ ⟨hz, mem_ball_self S.radius_pos⟩
  have hRead : ContinuousOn (fun z ↦ S.continuationAmbientReadback i (e z)) Ω :=
    (S.contDiffOn_continuationAmbientReadback i).continuousOn.comp he.continuous.continuousOn heD
  have hAmbient : ContinuousOn (fun z ↦
      mvfderiv I i (stripMap (S.map 0) (ρ z)) (v z)) Ω :=
    (i.contMDiff.contMDiff_mvfderiv_apply (m := ∞) (by simp)).continuous.comp_continuousOn hv
  refine (hRead.clm_apply hAmbient).congr fun z hz ↦ ?_
  let read (p : M) : A := mvfderiv I i p (show E from v z)
  have hPoint : read (stripMap (S.map 0) (ρ z)) = read (S.tube (ρ z, 0)) :=
    congrArg read (S.continuation_stripMap_zero_eq (ρ z))
  have hFrame : S.frame 0 (ρ z) (v z) =
      S.tube_frame (ρ z) 0 (mem_ball_self S.radius_pos) (v z) :=
    DFunLike.congr_fun (S.continuation_frame_zero_eq hz) (show E from v z)
  have hPhysical : S.continuationAmbientReadback i (ρ z, 0) (read (S.tube (ρ z, 0))) =
      S.tube_frame (ρ z) 0 (mem_ball_self S.radius_pos) (v z) := by
    simpa only [read, mvfderiv_apply_eq_mfderiv_apply] using
      S.continuationAmbientReadback_apply i (z := ρ z) hz (mem_ball_self S.radius_pos) (v z)
  exact hFrame.trans (hPhysical.symm.trans
    (congrArg (S.continuationAmbientReadback i (ρ z, 0)) hPoint).symm)

end JainFirst.NativeInterface.V2.SpatialStripTube
