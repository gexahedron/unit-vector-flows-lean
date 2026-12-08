module

public import JainFirst.Unconditional.ContinuationBreakingFrames.SpliceFrames
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
public import JainFirst.Pairwise.NativeSelectedContinuationSectionFrameBound
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# The retained spliced frames of one sphere-product breaking (roadmap R2)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`).

For a breaking on the sphere product `D → UnitSphere` whose chord-flow coordinates have a ROTATION
flow on the strip width (`ChordRotationFlow`: `rawPt (C.flow t p d) = rot d t *ᵥ rawPt (p d)` for
`t ∈ [0, 1]`, the case of every round height Hamiltonian and of the zero Hamiltonian), and whose two
pieces have bounded ambient first jet on the closed strip:

* `NegativeSplicedFrames` / `PositiveSplicedFrames`: the data retained before the neck length
  (certified transports `Tu`, `Tw` of the two STRAIGHTENED fixed pieces, with their certificates
  `Tu_certified`, `Tw_certified` as fields) and, for every
  `R ≥ start`, ONE rotation field of the literal preglue with
  - a derivative bound `frameBound` independent of `R` (`field_bound`),
  - the ambient preglue's derivative bound `mapBound` independent of `R` (`map_bound`),
  - the retained-frame formulas off the window (`field_left`, `field_right`): rotation times the
    fixed certified transport of the straightened piece times a constant rotation;
* `nonempty_negativeSplicedFrames`, `nonempty_positiveSplicedFrames`: they exist.

Generic tools: `rotateAmbient` (the ambient action of a rotation field), its uniform derivative
bound, and the straightening identities of a `ChordRotationFlow`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Native.BlockG2 (lengthShift lengthShift_start lengthShift_finish
  lengthShift_stripParameter)
open JainFirst.Unconditional.StageGluing.Frames.Transport (SpliceData SpliceFixed rawPt
  transpose_mul_self_of_mem mul_transpose_self_of_mem transpose_mem_of_mem uniqueDiffOn_closedStrip'
  exists_window_control)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "S₀" => Floer.closedStrip
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)

/-! ## The ambient action of a rotation field -/

/-- Matrix-vector multiplication as a continuous bilinear map. -/
def mulVecBil : M₃ →L[ℝ] (R³ →L[ℝ] R³) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (R³ →ₗ[ℝ] R³) ≃ₗ[ℝ] (R³ →L[ℝ] R³)).toLinearMap ∘ₗ
      (Matrix.toLin' : M₃ ≃ₗ[ℝ] (R³ →ₗ[ℝ] R³)).toLinearMap)

theorem mulVecBil_apply (M : M₃) (v : R³) : mulVecBil M v = M *ᵥ v := by
  simp [mulVecBil, Matrix.toLin'_apply]

/-- Transposition as a continuous linear map. -/
def transposeCLM : M₃ →L[ℝ] M₃ :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap

theorem transposeCLM_apply (M : M₃) : transposeCLM M = Mᵀ := by
  simp [transposeCLM]

section Rotate

variable {D : Type} [Fintype D]

/-- The ambient action of a field of matrices on `D → Vec3`: `(t, y) ↦ (Q d t · y d)_d`. -/
def rotateAmbient (Q : D → ℝ → M₃) (p : ℝ × (D → Vec3)) : D → Vec3 :=
  fun d ↦ (eL).symm (Q d p.1 *ᵥ eL (p.2 d))

theorem contDiff_rotateAmbient {Q : D → ℝ → M₃} (hQ : ∀ d, ContDiff ℝ ∞ (Q d)) :
    ContDiff ℝ ∞ (rotateAmbient Q) := by
  refine contDiff_pi.2 fun d ↦ ?_
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × (D → Vec3) ↦ mulVecBil (Q d p.1)) :=
    mulVecBil.contDiff.comp ((hQ d).comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × (D → Vec3) ↦ eL (p.2 d)) :=
    (eL).contDiff.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d).contDiff.comp
      contDiff_snd)
  have h3 := (eL).symm.contDiff.comp (h1.clm_apply h2)
  convert h3 using 1
  funext p
  simp only [Function.comp_apply, mulVecBil_apply, rotateAmbient]

/-- **Uniform derivative bound of the ambient action** along a strip map with values in the unit
ball: one constant depending only on the matrix field. -/
theorem exists_rotateAmbient_bound {Q : D → ℝ → M₃} (hQ : ∀ d, ContDiff ℝ ∞ (Q d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Point → (D → Vec3)) (z : Point), z ∈ S₀ → ‖Y z‖ ≤ 1 →
      DifferentiableWithinAt ℝ Y S₀ z →
      ‖fderivWithin ℝ (fun w ↦ rotateAmbient Q (w.2, Y w)) S₀ z‖ ≤
        C * (1 + ‖fderivWithin ℝ Y S₀ z‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_bound_of_compact (contDiff_rotateAmbient hQ)
    (isCompact_Icc.prod (isCompact_closedBall (0 : D → Vec3) 1))
  refine ⟨C, hC0, fun Y z hz hY hdY ↦ ?_⟩
  let LY := fderivWithin ℝ Y S₀ z
  have hF : HasFDerivWithinAt (fun w : Point ↦ (w.2, Y w))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod LY) S₀ z :=
    hasFDerivAt_snd.hasFDerivWithinAt.prodMk hdY.hasFDerivWithinAt
  have hmem : ((z.2, Y z) : ℝ × (D → Vec3)) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : D → Vec3) 1 :=
    ⟨hz, mem_closedBall_zero_iff.mpr hY⟩
  have hG := ((contDiff_rotateAmbient hQ).differentiable (by simp) (z.2, Y z)).hasFDerivAt
  have hcomp := hG.comp_hasFDerivWithinAt z hF
  change HasFDerivWithinAt (fun w ↦ rotateAmbient Q (w.2, Y w)) _ S₀ z at hcomp
  rw [hcomp.fderivWithin (uniqueDiffOn_closedStrip' z hz)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC _ hmem) ?_
    (norm_nonneg _) hC0)
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  have := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  have := norm_nonneg LY
  exact max_le (by linarith) (by linarith)

/-- The ambient inclusion of the sphere product reads the sphere coordinates. -/
theorem sphereIncl_apply (x : D → UnitSphere) (d : D) :
    cobordismFixedBoundary_sphereProductInclusion D x d = (x d : Vec3) := by
  have he : ⇑(cobordismFixedBoundary_sphereProductInclusion D) = sphereProductInclusion D := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  rw [he]
  rfl

theorem norm_sphereIncl_le (x : D → UnitSphere) :
    ‖cobordismFixedBoundary_sphereProductInclusion D x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun d ↦ ?_
  rw [sphereIncl_apply]
  simp

/-- The raw coordinates of one sphere factor, read linearly from the ambient inclusion. -/
def rawProj (d : D) : (D → Vec3) →L[ℝ] R³ :=
  (eL).toContinuousLinearMap.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d)

theorem rawProj_sphereIncl (x : D → UnitSphere) (d : D) :
    rawProj d (cobordismFixedBoundary_sphereProductInclusion D x) = rawPt (x d) := by
  simp only [rawProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearEquiv.coe_coe, sphereIncl_apply]
  rfl

theorem sphereIncl_eq_rotateAmbient {Q : D → ℝ → M₃} {x y : D → UnitSphere} {t : ℝ}
    (h : ∀ d, rawPt (x d) = Q d t *ᵥ rawPt (y d)) :
    cobordismFixedBoundary_sphereProductInclusion D x =
      rotateAmbient Q (t, cobordismFixedBoundary_sphereProductInclusion D y) := by
  funext d
  apply (eL).injective
  simp only [rotateAmbient, ContinuousLinearEquiv.apply_symm_apply, sphereIncl_apply]
  exact h d

/-- The raw derivative of one sphere factor is bounded by the ambient derivative. -/
theorem norm_fderivWithin_raw_le {Y : Point → D → UnitSphere} {z : Point} (hz : z ∈ S₀)
    (hY : DifferentiableWithinAt ℝ (fun w ↦ cobordismFixedBoundary_sphereProductInclusion D (Y w))
      S₀ z) (d : D) :
    ‖fderivWithin ℝ (fun w ↦ rawPt (Y w d)) S₀ z‖ ≤
      ‖rawProj d‖ * ‖fderivWithin ℝ (fun w ↦ cobordismFixedBoundary_sphereProductInclusion D (Y w))
        S₀ z‖ := by
  have he : (fun w ↦ rawPt (Y w d)) =
      fun w ↦ rawProj d (cobordismFixedBoundary_sphereProductInclusion D (Y w)) := by
    funext w
    rw [rawProj_sphereIncl]
  have h := (rawProj d).hasFDerivAt.comp_hasFDerivWithinAt z hY.hasFDerivWithinAt
  change HasFDerivWithinAt
    (fun w ↦ rawProj d (cobordismFixedBoundary_sphereProductInclusion D (Y w))) _ S₀ z at h
  rw [he, h.fderivWithin (uniqueDiffOn_closedStrip' z hz)]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end Rotate

/-! ## Chord-flow coordinates with a rotation flow -/

section Flow

variable {D : Type} [Fintype D] {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)} {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The chord flow of the coordinates acts on the strip width by a smooth field of rotations (the
round height and zero Hamiltonians). -/
structure ChordRotationFlow (C : ChordFlowCoordinates P L₀ L₁ γ V) extends RotationFamily D where
  flow_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (p : D → UnitSphere) (d : D),
    rawPt (C.flow t p d) = rot d t *ᵥ rawPt (p d)

variable {C : ChordFlowCoordinates P L₀ L₁ γ V} (F : ChordRotationFlow C)

theorem ChordRotationFlow.back_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : D → UnitSphere) (d : D) :
    rawPt (C.back t p d) = (F.rot d t)ᵀ *ᵥ rawPt (p d) := by
  have h := F.flow_eq t ht (C.back t p) d
  rw [C.flow_back] at h
  rw [h, Matrix.mulVec_mulVec, transpose_mul_self_of_mem (F.mem d t), Matrix.one_mulVec]

/-- Every compactified map is its straightened form rotated forward. -/
theorem ChordRotationFlow.raw_straightC (m : C(Square, D → UnitSphere)) (q : Square) (d : D) :
    rawPt (m q d) = F.rot d (q.2 : ℝ) *ᵥ rawPt (C.straightC m q d) := by
  have h := F.flow_eq (q.2 : ℝ) q.2.property (C.straightC m q) d
  change rawPt (C.flow (q.2 : ℝ) (C.back (q.2 : ℝ) (m q)) d) = _ at h
  rw [C.flow_back] at h
  exact h

theorem ChordRotationFlow.incl_straight (m : C(Square, D → UnitSphere)) {z : Point} (hz : z ∈ S₀) :
    cobordismFixedBoundary_sphereProductInclusion D (C.straight m z) =
      rotateAmbient (fun d t ↦ (F.rot d t)ᵀ)
        (z.2, cobordismFixedBoundary_sphereProductInclusion D (stripMap m z)) :=
  sphereIncl_eq_rotateAmbient fun d ↦ F.back_eq hz _ d

theorem ChordRotationFlow.incl_strip (m : C(Square, D → UnitSphere)) {z : Point} (hz : z ∈ S₀) :
    cobordismFixedBoundary_sphereProductInclusion D (stripMap m z) =
      rotateAmbient F.rot (z.2, cobordismFixedBoundary_sphereProductInclusion D (C.straight m z)) := by
  refine sphereIncl_eq_rotateAmbient fun d ↦ ?_
  have h := F.flow_eq z.2 hz (C.straight m z) d
  change rawPt (C.flow z.2 (C.back z.2 (stripMap m z)) d) = _ at h
  rw [C.flow_back] at h
  exact h

theorem ChordRotationFlow.transpose_smooth (d : D) : ContDiff ℝ ∞ (fun t ↦ (F.rot d t)ᵀ) := by
  have h := transposeCLM.contDiff.comp (F.smooth d)
  convert h using 1
  funext t
  simp [transposeCLM_apply]

include F in
/-- The straightened ambient map has bounded derivative when the map has. -/
theorem ChordRotationFlow.exists_straight_bound (m : C(Square, D → UnitSphere))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap m) S₀) {B : ℝ}
    (hB : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap m z)) S₀ z‖ ≤ B) :
    ∃ B' : ℝ, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (C.straight m z)) S₀ z‖ ≤ B' := by
  obtain ⟨Cq, hCq0, hCq⟩ := exists_rotateAmbient_bound (Q := fun d t ↦ (F.rot d t)ᵀ)
    F.transpose_smooth
  refine ⟨Cq * (1 + B), fun z hz ↦ ?_⟩
  have hd : DifferentiableWithinAt ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap m z)) S₀ z :=
    (((cobordismFixedBoundary_sphereProductInclusion D).contMDiff.comp_contMDiffOn hm).contDiffOn
      |>.differentiableOn (by simp)) z hz
  have hEq : EqOn (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D (C.straight m z))
      (fun w ↦ rotateAmbient (fun d t ↦ (F.rot d t)ᵀ)
        (w.2, cobordismFixedBoundary_sphereProductInclusion D (stripMap m w))) S₀ :=
    fun w hw ↦ F.incl_straight m hw
  rw [fderivWithin_congr' hEq hz]
  refine (hCq (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D (stripMap m z)) z hz
    (norm_sphereIncl_le _) hd).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith [hB z hz]) hCq0

include F in
/-- **Unstraightening bound.** One constant `C` such that for EVERY compactified map the ambient
derivative is at most `C (1 + ‖ambient derivative of the straightened map‖)`. -/
theorem ChordRotationFlow.exists_unstraight_bound :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (m : C(Square, D → UnitSphere)) (z : Point), z ∈ S₀ →
      DifferentiableWithinAt ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
        (C.straight m z)) S₀ z →
      ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D (stripMap m z))
        S₀ z‖ ≤ C₀ * (1 + ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
          (C.straight m z)) S₀ z‖) := by
  obtain ⟨Cq, hCq0, hCq⟩ := exists_rotateAmbient_bound (Q := F.rot) F.smooth
  refine ⟨Cq, hCq0, fun m z hz hd ↦ ?_⟩
  have hEq : EqOn (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D (stripMap m z))
      (fun w ↦ rotateAmbient F.rot
        (w.2, cobordismFixedBoundary_sphereProductInclusion D (C.straight m w))) S₀ :=
    fun w hw ↦ F.incl_strip m hw
  rw [fderivWithin_congr' hEq hz]
  exact hCq (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D (C.straight m z)) z hz
    (norm_sphereIncl_le _) hd

/-- The sphere coordinate of a straightened smooth map is smooth. -/
theorem straightC_coordinate_smooth (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (m : C(Square, D → UnitSphere))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap m) S₀) (d : D) :
    ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap (stripSphereCoordinate (C.straightC m) d)) S₀ := by
  have h := (contMDiff_apply (i := d) : ContMDiff (sphereProductModel D) (𝓡 2) ∞
    (fun x : D → UnitSphere ↦ x d)).comp_contMDiffOn (C.straight_smooth m hm)
  refine (h.mono fun z hz ↦ ⟨mem_univ _, hz⟩).congr fun z hz ↦ ?_
  rw [show stripMap (stripSphereCoordinate (C.straightC m) d) z = stripMap (C.straightC m) z d from
    stripSphereCoordinate_apply_eq _ _ _, C.stripMap_straightC m hz]
  rfl

/-- The raw sphere coordinate of a straightened map, in strip coordinates. -/
theorem raw_straightC_coordinate (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (m : C(Square, D → UnitSphere)) (d : D) :
    EqOn (fun z ↦ rawPt (stripMap (stripSphereCoordinate (C.straightC m) d) z))
      (fun z ↦ rawPt (C.straight m z d)) S₀ := by
  intro z hz
  change rawPt (stripSphereCoordinate (C.straightC m) d (stripParameter z.1, chordParameter z.2)) = _
  rw [stripSphereCoordinate_apply_eq]
  change rawPt (stripMap (C.straightC m) z d) = _
  rw [C.stripMap_straightC m hz]

/-- The raw coordinate of the straightened map has derivative bounded by the ambient one. -/
theorem norm_fderivWithin_straight_raw_le (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (m : C(Square, D → UnitSphere))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap m) S₀) (d : D)
    {z : Point} (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (stripSphereCoordinate (C.straightC m) d) z)) S₀ z‖ ≤
      ‖rawProj d‖ * ‖fderivWithin ℝ (fun w ↦ cobordismFixedBoundary_sphereProductInclusion D
        (C.straight m w)) S₀ z‖ := by
  rw [fderivWithin_congr' (raw_straightC_coordinate C m d) hz]
  exact norm_fderivWithin_raw_le (Y := C.straight m) hz
    (((contDiffOn_straight_ambient C (cobordismFixedBoundary_sphereProductInclusion D) m hm)
      |>.differentiableOn (by simp)) z hz) d

/-- The raw sphere coordinate of a straightened smooth map is smooth on the closed strip. -/
theorem raw_straightC_coordinate_smooth (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (m : C(Square, D → UnitSphere))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap m) S₀) (d : D) :
    ContDiffOn ℝ ∞ (fun z ↦ rawPt (stripMap (stripSphereCoordinate (C.straightC m) d) z)) S₀ := by
  refine ((rawProj d).contDiff.comp_contDiffOn
    (contDiffOn_straight_ambient C (cobordismFixedBoundary_sphereProductInclusion D) m hm)).congr
    fun z hz ↦ ?_
  rw [Function.comp_apply, rawProj_sphereIncl]
  exact raw_straightC_coordinate C m d hz

/-- The raw coordinate of the compactified straightened map has derivative bounded by the ambient
one (strip-map form). -/
theorem norm_fderivWithin_straightC_raw_le (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (m : C(Square, D → UnitSphere))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap m) S₀) (d : D)
    {z : Point} (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (C.straightC m) z d)) S₀ z‖ ≤
      ‖rawProj d‖ * ‖fderivWithin ℝ (fun w ↦ cobordismFixedBoundary_sphereProductInclusion D
        (C.straight m w)) S₀ z‖ := by
  have hEq : EqOn (fun z ↦ rawPt (stripMap (C.straightC m) z d))
      (fun z ↦ rawPt (C.straight m z d)) S₀ := fun w hw ↦ by
    simp only [C.stripMap_straightC m hw]
  rw [fderivWithin_congr' hEq hz]
  exact norm_fderivWithin_raw_le (Y := C.straight m) hz
    (((contDiffOn_straight_ambient C (cobordismFixedBoundary_sphereProductInclusion D) m hm)
      |>.differentiableOn (by simp)) z hz) d

end Flow

/-! ## Common bound on the raw projections -/

/-- One bound for the norms of all raw projections. -/
def rawProjBound (D : Type) [Fintype D] : ℝ := ∑ d : D, ‖rawProj (D := D) d‖

theorem norm_rawProj_le {D : Type} [Fintype D] (d : D) : ‖rawProj d‖ ≤ rawProjBound D :=
  Finset.single_le_sum (f := fun d ↦ ‖rawProj (D := D) d‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ d)

theorem rawProjBound_nonneg (D : Type) [Fintype D] : 0 ≤ rawProjBound D :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-! ## The negative breaking -/

section Negative

variable {D : Type} [Fintype D] {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {lower upper : ChordInterval → Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {input : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}

/-- **Neck closeness (negative breaking).** For long necks the straightened preglue is uniformly
close to the chord start on the window `|s + R/2| ≤ 1`. -/
theorem eventually_negative_neck_close (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ S₀, |z.1 + R / 2| ≤ 1 →
      dist (stripMap (C.straightC (negativeBreakingPreglue C w u R)) z) (x.val chordStart) ≤ η := by
  let ψ := C.chart.toOpenPartialHomeomorph
  have h0 : (0 : V) ∈ ψ.target := by
    rw [← C.center_zero]
    exact ψ.map_source C.center_mem
  have hsymm0 : ψ.symm 0 = x.val chordStart := by
    rw [← C.center_zero]
    exact ψ.left_inv C.center_mem
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (ψ.continuousAt_symm h0) η hη
  obtain ⟨R₀, hR₀⟩ := exists_negativeBreakingPreglueAt C w u hcol
  filter_upwards [eventually_ge_atTop R₀, eventually_negativeWindow_small C w u (half_pos hδ)]
    with R hR hW
  intro z hz hz1
  have hA := hR₀.at_length R hR
  obtain ⟨hus, hun, hws, hwn⟩ := hW z hz hz1
  rw [C.stripMap_straightC _ hz]
  obtain ⟨v, hv, hveq⟩ : ∃ v : V, ‖v‖ < δ ∧
      C.straight (negativeBreakingPreglue C w u R) z = ψ.symm v := by
    by_cases hl : z.1 + R / 2 ≤ -1
    · have hb := hA.beyond z hz (by linarith)
      refine ⟨ψ (C.straight u.map (z + (R, 0))), lt_trans hun (half_lt_self hδ), ?_⟩
      rw [ψ.left_inv hus]
      change C.back z.2 _ = C.back (z + (R, 0)).2 _
      rw [hb]
      simp
    by_cases hr : 1 ≤ z.1 + R / 2
    · have hc := hA.central z hz (by linarith)
      refine ⟨ψ (C.straight w.map z), lt_trans hwn (half_lt_self hδ), ?_⟩
      rw [ψ.left_inv hws]
      change C.back z.2 _ = C.back z.2 _
      rw [hc]
    have hwin : |z.1 + R / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨TauCeti.Floer.pregluingCutoff (z.1 + R / 2) • C.chart (C.straight u.map (z + (R, 0))) +
        TauCeti.Floer.pregluingCutoff (-(z.1 + R / 2)) • C.chart (C.straight w.map z), ?_, ?_⟩
    · have h := norm_cutoff_combination_lt hun hwn (z.1 + R / 2)
      linarith
    · change C.back z.2 (stripMap (negativeBreakingPreglue C w u R) z) = _
      rw [hA.formula z hz]
      unfold ChordFlowCoordinates.negativeFormula
      rw [C.back_flow, C.negativeSplice_window w.map u.map hwin]
  rw [hveq, ← hsymm0]
  exact (hcont (by rwa [dist_zero_right])).le

/-- **The retained spliced frames of a negative sphere-product breaking.** Data chosen before the
neck length: the certified transports `Tu`, `Tw` of the two straightened fixed pieces. For every
`R ≥ start`: one rotation field of the literal preglue, its derivative bound and the preglue's
ambient derivative bound independent of `R`, and the retained frame off the window (rotation
times the fixed certified transport times a constant rotation). -/
structure NegativeSplicedFrames (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
    (F : ChordRotationFlow C) where
  /-- Certified transports of the straightened endpoint strip, chosen before the neck length. -/
  Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (C.straightC u.map) d)
  /-- Certified transports of the straightened continuation strip, chosen before the neck length. -/
  Tw : ∀ d, SphereStripTransport (stripSphereCoordinate (C.straightC w.map) d)
  /-- The neck length from which the frames are defined. -/
  start : ℝ
  start_at : NegativeBreakingPreglueAt C w u start
  /-- The ambient first-derivative bound of the preglue, independent of `R`. -/
  mapBound : ℝ
  map_bound : ∀ R, start ≤ R → ∀ z ∈ S₀,
    ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap (negativeBreakingPreglue C w u R) z)) S₀ z‖ ≤ mapBound
  /-- The retained rotation field of the preglue at each neck length. -/
  field : ∀ R, start ≤ R → RotationField (negativeBreakingPreglue C w u R)
  /-- Its derivative bound, independent of `R`. -/
  frameBound : ℝ
  field_bound : ∀ R (hR : start ≤ R), ∀ z ∈ S₀,
    ‖fderivWithin ℝ (stripMap (field R hR).matrixMap) S₀ z‖ ≤ frameBound
  /-- The constant left alignment. -/
  leftAlign : ∀ R, start ≤ R → D → M₃
  leftAlign_mem : ∀ R (hR : start ≤ R) d, leftAlign R hR d ∈ SO₃
  /-- Beyond the window the retained frame is the rotated fixed transport of `û(· + R)`. -/
  field_left : ∀ R (hR : start ≤ R) d, ∀ z ∈ S₀, z.1 ≤ -(R / 2) - 1 →
    (field R hR).matrix d (stripParameter z.1, chordParameter z.2) =
      F.rot d z.2 * stripMap (Tu d).matrix (z.1 + R, z.2) * leftAlign R hR d
  /-- The constant right alignment. -/
  rightAlign : ∀ R, start ≤ R → D → M₃
  rightAlign_mem : ∀ R (hR : start ≤ R) d, rightAlign R hR d ∈ SO₃
  /-- On the central region the retained frame is the rotated fixed transport of `ŵ`. -/
  field_right : ∀ R (hR : start ≤ R) d, ∀ z ∈ S₀, -(R / 2) + 1 ≤ z.1 →
    (field R hR).matrix d (stripParameter z.1, chordParameter z.2) =
      F.rot d z.2 * stripMap (Tw d).matrix z * rightAlign R hR d
  /-- The transport of the straightened endpoint strip has certified tails. -/
  Tu_certified : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (C.straightC u.map) d)
    (Tu d).matrix
  /-- The transport of the straightened continuation strip has certified tails. -/
  Tw_certified : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (C.straightC w.map) d)
    (Tw d).matrix

/-- **The retained spliced frames of a negative breaking exist**, for every matched pair, as soon
as the chord flow is a rotation flow and the two pieces have bounded ambient first jet. -/
theorem nonempty_negativeSplicedFrames [FiniteDimensional ℝ V]
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y) (F : ChordRotationFlow C)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁)
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap w.map z)) S₀ z‖ ≤ B) :
    Nonempty (NegativeSplicedFrames C w u F) := by
  classical
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  obtain ⟨Bu, hBu⟩ := hBu
  obtain ⟨Bw, hBw⟩ := hBw
  obtain ⟨Bu', hBu'⟩ := F.exists_straight_bound u.map u.smooth hBu
  obtain ⟨Bw', hBw'⟩ := F.exists_straight_bound w.map w.smooth hBw
  obtain ⟨B₁, hB₁⟩ := exists_negative_straight_fderiv_bound C w u incl hcol hBu' hBw'
  have hTuEx (d : D) : ∃ T : SphereStripTransport (stripSphereCoordinate (C.straightC u.map) d),
      SphereStripCertifiedTails (stripSphereCoordinate (C.straightC u.map) d) T.matrix :=
    exists_sphereStripTransport_certified _ (straightC_coordinate_smooth C u.map u.smooth d)
  have hTwEx (d : D) : ∃ T : SphereStripTransport (stripSphereCoordinate (C.straightC w.map) d),
      SphereStripCertifiedTails (stripSphereCoordinate (C.straightC w.map) d) T.matrix :=
    exists_sphereStripTransport_certified _ (straightC_coordinate_smooth C w.map w.smooth d)
  choose Tu hTuC using hTuEx
  choose Tw hTwC using hTwEx
  have hπ := rawProjBound_nonneg D
  have hTuB (d : D) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (Tu d).matrix) S₀ z‖ ≤ C' := by
    obtain ⟨Cc, hCc, h⟩ := (hTuC d).exists_globalFirstJetBound (B := rawProjBound D * max Bu' 0)
      (raw_straightC_coordinate_smooth C u.map u.smooth d) (Tu d).smooth (by positivity)
      (fun z hz ↦ (norm_fderivWithin_straight_raw_le C u.map u.smooth d hz).trans
        (mul_le_mul (norm_rawProj_le d) ((hBu' z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    exact ⟨Cc, hCc, h⟩
  have hTwB (d : D) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (Tw d).matrix) S₀ z‖ ≤ C' := by
    obtain ⟨Cc, hCc, h⟩ := (hTwC d).exists_globalFirstJetBound (B := rawProjBound D * max Bw' 0)
      (raw_straightC_coordinate_smooth C w.map w.smooth d) (Tw d).smooth (by positivity)
      (fun z hz ↦ (norm_fderivWithin_straight_raw_le C w.map w.smooth d hz).trans
        (mul_le_mul (norm_rawProj_le d) ((hBw' z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    exact ⟨Cc, hCc, h⟩
  have hF (d : D) : SpliceFixed (Tu d) (Tw d) (x.val chordStart d)
      (unitOrtho (x.val chordStart d)) := by
    refine spliceFixed_of_ends (Tu d) (Tw d) (fun t ↦ ?_) (fun t ↦ ?_)
    · rw [stripSphereCoordinate_apply_eq]
      change C.back (t : ℝ) (u.map (chordFinish, t)) d = _
      rw [u.atInput t, C.back_chord]
    · rw [stripSphereCoordinate_apply_eq]
      change C.back (t : ℝ) (w.map (chordStart, t)) d = _
      rw [w.atOutput t, C.back_chord]
  obtain ⟨Cspl, hCspl0, hCspl⟩ := exists_splicedRotationField_bound F.toRotationFamily hTuB hTwB hF
  obtain ⟨Cun, hCun0, hCun⟩ := F.exists_unstraight_bound
  choose η hη R₁ hW using fun d : D ↦ exists_window_control (hF d) one_pos
  have hclose : ∀ᶠ R : ℝ in atTop, ∀ d, ∀ z ∈ S₀, |z.1 + R / 2| ≤ 1 →
      dist (stripMap (C.straightC (negativeBreakingPreglue C w u R)) z) (x.val chordStart) ≤ η d :=
    eventually_all.2 fun d ↦ eventually_negative_neck_close C w u hcol (hη d)
  have hR₁ : ∀ᶠ R : ℝ in atTop, ∀ d, R₁ d ≤ R / 2 :=
    eventually_all.2 fun d ↦ (eventually_ge_atTop (2 * R₁ d)).mono fun R hR ↦ by linarith
  obtain ⟨R₀, hR₀⟩ := exists_negativeBreakingPreglueAt C w u hcol
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((eventually_ge_atTop R₀).and (hB₁.and (hclose.and hR₁)))
  let start := max S R₀
  have hst (R : ℝ) (hR : start ≤ R) := hS R ((le_max_left _ _).trans hR)
  have hAt : NegativeBreakingPreglueAt C w u start := hR₀.mono (le_max_right _ _)
  have hN (R : ℝ) (hR : start ≤ R) : NeckSplice (C.straightC (negativeBreakingPreglue C w u R))
      (C.straightC u.map) (C.straightC w.map) R (-(R / 2)) := by
    have hA := hAt.at_length R hR
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun d ↦ ?_⟩
    · change C.back (q.2 : ℝ) (negativeBreakingPreglue C w u R q) =
        C.back (q.2 : ℝ) (u.map (lengthShift (R / 2 - -(R / 2)) q.1, q.2))
      rw [hA.beyond_compact q hq, compactStripShift_apply,
        show R / 2 - -(R / 2) = R by ring]
    · change C.back (q.2 : ℝ) (negativeBreakingPreglue C w u R q) =
        C.back (q.2 : ℝ) (w.map (lengthShift (-(R / 2) - -(R / 2)) q.1, q.2))
      rw [hA.central_compact q hq, sub_self, lengthShift_zero]
    · refine ((rawProj d).contDiff.comp_contDiffOn
        (contDiffOn_straight_ambient C incl _ hA.smooth)).congr fun z hz ↦ ?_
      simp only [Function.comp_apply, incl, rawProj_sphereIncl, C.stripMap_straightC _ hz]
  have hG (R : ℝ) (hR : start ≤ R) (d : D) :
      (neckSpliceData (hN R hR) d).Good (Tu d) (Tw d) (x.val chordStart d)
        (unitOrtho (x.val chordStart d)) := by
    refine (hW d (neckSpliceData (hN R hR) d) ?_ ?_).1
    · rw [neckSpliceData_R]
      exact (hst R hR).2.2.2 d
    · refine neckSpliceData_close (hN R hR) d (fun z hz hz1 ↦ ?_)
      rw [sub_neg_eq_add] at hz1
      exact (hst R hR).2.2.1 d z hz hz1
  let ρ := F.toRotationFamily
  let field : ∀ R, start ≤ R → RotationField (negativeBreakingPreglue C w u R) :=
    fun R hR ↦ splicedRotationField ρ (hN R hR) hF (hG R hR) (F.raw_straightC _)
  have hYbound (R : ℝ) (hR : start ≤ R) (d : D) (z : Point) (hz : z ∈ S₀) :
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (C.straightC (negativeBreakingPreglue C w u R)) z d))
        S₀ z‖ ≤ rawProjBound D * max B₁ 0 :=
    (norm_fderivWithin_straightC_raw_le C _ (hAt.at_length R hR).smooth d hz).trans
      (mul_le_mul (norm_rawProj_le d) (((hst R hR).2.1 z hz).trans (le_max_left _ _))
        (norm_nonneg _) hπ)
  refine ⟨{
    Tu := Tu
    Tw := Tw
    start := start
    start_at := hAt
    mapBound := Cun * (1 + max B₁ 0)
    map_bound := fun R hR z hz ↦ ?_
    field := field
    frameBound := Cspl * (rawProjBound D * max B₁ 0 + 1)
    field_bound := fun R hR z hz ↦ hCspl _ _ R _ (hN R hR) (hG R hR) (F.raw_straightC _) z hz _
      (by positivity) fun d ↦ hYbound R hR d z hz
    leftAlign := fun R hR ↦ ContinuationBreakingFrames.leftAlign ρ (hN R hR) hF (hG R hR)
    leftAlign_mem := fun R hR d ↦ ContinuationBreakingFrames.leftAlign_mem ρ (hN R hR) hF (hG R hR) d
    field_left := fun R hR d z hz hzl ↦ ?_
    rightAlign := fun R hR ↦ ContinuationBreakingFrames.rightAlign ρ (hN R hR) hF (hG R hR)
    rightAlign_mem := fun R hR d ↦
      ContinuationBreakingFrames.rightAlign_mem ρ (hN R hR) hF (hG R hR) d
    field_right := fun R hR d z hz hzr ↦ ?_
    Tu_certified := hTuC
    Tw_certified := hTwC }⟩
  · have hd : DifferentiableWithinAt ℝ (fun z ↦ incl (C.straight (negativeBreakingPreglue C w u R) z))
        S₀ z := ((contDiffOn_straight_ambient C incl _ (hAt.at_length R hR).smooth).differentiableOn
          (by simp)) z hz
    refine (hCun _ z hz hd).trans (mul_le_mul_of_nonneg_left ?_ hCun0)
    linarith [((hst R hR).2.1 z hz).trans (le_max_left B₁ 0)]
  · have h := splicedRotationField_matrix_left ρ (hN R hR) hF (hG R hR) (F.raw_straightC _) d hz
      (by linarith)
    rwa [show R / 2 - -(R / 2) = R by ring] at h
  · have h := splicedRotationField_matrix_right ρ (hN R hR) hF (hG R hR) (F.raw_straightC _) d hz
      (by linarith)
    rwa [show z.1 + (-(R / 2) - -(R / 2)) = z.1 by ring, Prod.mk.eta] at h

end Negative

/-! ## The positive breaking -/

section Positive

variable {D : Type} [Fintype D] {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {lower upper : ChordInterval → Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {output : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P L₀ L₁}

/-- **Neck closeness (positive breaking).** For long necks the straightened preglue is uniformly
close to the chord start on the window `|s - R/2| ≤ 1`. -/
theorem eventually_positive_neck_close (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ S₀, |z.1 - R / 2| ≤ 1 →
      dist (stripMap (C.straightC (positiveBreakingPreglue C w u R)) z) (x.val chordStart) ≤ η := by
  let ψ := C.chart.toOpenPartialHomeomorph
  have h0 : (0 : V) ∈ ψ.target := by
    rw [← C.center_zero]
    exact ψ.map_source C.center_mem
  have hsymm0 : ψ.symm 0 = x.val chordStart := by
    rw [← C.center_zero]
    exact ψ.left_inv C.center_mem
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (ψ.continuousAt_symm h0) η hη
  obtain ⟨R₀, hR₀⟩ := exists_positiveBreakingPreglueAt C w u hcol
  filter_upwards [eventually_ge_atTop R₀, eventually_positiveWindow_small C w u (half_pos hδ)]
    with R hR hW
  intro z hz hz1
  have hA := hR₀.at_length R hR
  obtain ⟨hws, hwn, hus, hun⟩ := hW z hz hz1
  rw [C.stripMap_straightC _ hz]
  obtain ⟨v, hv, hveq⟩ : ∃ v : V, ‖v‖ < δ ∧
      C.straight (positiveBreakingPreglue C w u R) z = ψ.symm v := by
    by_cases hl : z.1 - R / 2 ≤ -1
    · have hc := hA.central z hz (by linarith)
      refine ⟨ψ (C.straight w.map z), lt_trans hwn (half_lt_self hδ), ?_⟩
      rw [ψ.left_inv hws]
      change C.back z.2 _ = C.back z.2 _
      rw [hc]
    by_cases hr : 1 ≤ z.1 - R / 2
    · have hb := hA.beyond z hz (by linarith)
      refine ⟨ψ (C.straight u.map (z - (R, 0))), lt_trans hun (half_lt_self hδ), ?_⟩
      rw [ψ.left_inv hus]
      change C.back z.2 _ = C.back (z - (R, 0)).2 _
      rw [hb]
      simp
    have hwin : |z.1 - R / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨TauCeti.Floer.pregluingCutoff (z.1 - R / 2) • C.chart (C.straight w.map z) +
        TauCeti.Floer.pregluingCutoff (-(z.1 - R / 2)) • C.chart (C.straight u.map (z - (R, 0))),
      ?_, ?_⟩
    · have h := norm_cutoff_combination_lt hwn hun (z.1 - R / 2)
      linarith
    · change C.back z.2 (stripMap (positiveBreakingPreglue C w u R) z) = _
      rw [hA.formula z hz]
      unfold ChordFlowCoordinates.positiveFormula
      rw [C.back_flow, C.positiveSplice_window w.map u.map hwin]
  rw [hveq, ← hsymm0]
  exact (hcont (by rwa [dist_zero_right])).le

/-- **The retained spliced frames of a positive sphere-product breaking.** Data chosen before the
neck length: the certified transports `Tw`, `Tu` of the two straightened fixed pieces. For every
`R ≥ start`: one rotation field of the literal preglue, its derivative bound and the preglue's
ambient derivative bound independent of `R`, and the retained frame off the window (rotation
times the fixed certified transport times a constant rotation). -/
structure PositiveSplicedFrames (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
    (F : ChordRotationFlow C) where
  /-- Certified transports of the straightened continuation strip, chosen before the neck length. -/
  Tw : ∀ d, SphereStripTransport (stripSphereCoordinate (C.straightC w.map) d)
  /-- Certified transports of the straightened endpoint strip, chosen before the neck length. -/
  Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (C.straightC u.map) d)
  /-- The neck length from which the frames are defined. -/
  start : ℝ
  start_at : PositiveBreakingPreglueAt C w u start
  /-- The ambient first-derivative bound of the preglue, independent of `R`. -/
  mapBound : ℝ
  map_bound : ∀ R, start ≤ R → ∀ z ∈ S₀,
    ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap (positiveBreakingPreglue C w u R) z)) S₀ z‖ ≤ mapBound
  /-- The retained rotation field of the preglue at each neck length. -/
  field : ∀ R, start ≤ R → RotationField (positiveBreakingPreglue C w u R)
  /-- Its derivative bound, independent of `R`. -/
  frameBound : ℝ
  field_bound : ∀ R (hR : start ≤ R), ∀ z ∈ S₀,
    ‖fderivWithin ℝ (stripMap (field R hR).matrixMap) S₀ z‖ ≤ frameBound
  /-- The constant left alignment. -/
  leftAlign : ∀ R, start ≤ R → D → M₃
  leftAlign_mem : ∀ R (hR : start ≤ R) d, leftAlign R hR d ∈ SO₃
  /-- On the central region the retained frame is the rotated fixed transport of `ŵ`. -/
  field_left : ∀ R (hR : start ≤ R) d, ∀ z ∈ S₀, z.1 ≤ R / 2 - 1 →
    (field R hR).matrix d (stripParameter z.1, chordParameter z.2) =
      F.rot d z.2 * stripMap (Tw d).matrix z * leftAlign R hR d
  /-- The constant right alignment. -/
  rightAlign : ∀ R, start ≤ R → D → M₃
  rightAlign_mem : ∀ R (hR : start ≤ R) d, rightAlign R hR d ∈ SO₃
  /-- Beyond the window the retained frame is the rotated fixed transport of `û(· - R)`. -/
  field_right : ∀ R (hR : start ≤ R) d, ∀ z ∈ S₀, R / 2 + 1 ≤ z.1 →
    (field R hR).matrix d (stripParameter z.1, chordParameter z.2) =
      F.rot d z.2 * stripMap (Tu d).matrix (z.1 - R, z.2) * rightAlign R hR d
  /-- The transport of the straightened continuation strip has certified tails. -/
  Tw_certified : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (C.straightC w.map) d)
    (Tw d).matrix
  /-- The transport of the straightened endpoint strip has certified tails. -/
  Tu_certified : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate (C.straightC u.map) d)
    (Tu d).matrix

/-- **The retained spliced frames of a positive breaking exist**, for every matched pair, as soon
as the chord flow is a rotation flow and the two pieces have bounded ambient first jet. -/
theorem nonempty_positiveSplicedFrames [FiniteDimensional ℝ V]
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x) (F : ChordRotationFlow C)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁)
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_sphereProductInclusion D
      (stripMap w.map z)) S₀ z‖ ≤ B) :
    Nonempty (PositiveSplicedFrames C w u F) := by
  classical
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  obtain ⟨Bu, hBu⟩ := hBu
  obtain ⟨Bw, hBw⟩ := hBw
  obtain ⟨Bu', hBu'⟩ := F.exists_straight_bound u.map u.smooth hBu
  obtain ⟨Bw', hBw'⟩ := F.exists_straight_bound w.map w.smooth hBw
  obtain ⟨B₁, hB₁⟩ := exists_positive_straight_fderiv_bound C w u incl hcol hBu' hBw'
  have hTuEx (d : D) : ∃ T : SphereStripTransport (stripSphereCoordinate (C.straightC u.map) d),
      SphereStripCertifiedTails (stripSphereCoordinate (C.straightC u.map) d) T.matrix :=
    exists_sphereStripTransport_certified _ (straightC_coordinate_smooth C u.map u.smooth d)
  have hTwEx (d : D) : ∃ T : SphereStripTransport (stripSphereCoordinate (C.straightC w.map) d),
      SphereStripCertifiedTails (stripSphereCoordinate (C.straightC w.map) d) T.matrix :=
    exists_sphereStripTransport_certified _ (straightC_coordinate_smooth C w.map w.smooth d)
  choose Tu hTuC using hTuEx
  choose Tw hTwC using hTwEx
  have hπ := rawProjBound_nonneg D
  have hTuB (d : D) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (Tu d).matrix) S₀ z‖ ≤ C' := by
    obtain ⟨Cc, hCc, h⟩ := (hTuC d).exists_globalFirstJetBound (B := rawProjBound D * max Bu' 0)
      (raw_straightC_coordinate_smooth C u.map u.smooth d) (Tu d).smooth (by positivity)
      (fun z hz ↦ (norm_fderivWithin_straight_raw_le C u.map u.smooth d hz).trans
        (mul_le_mul (norm_rawProj_le d) ((hBu' z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    exact ⟨Cc, hCc, h⟩
  have hTwB (d : D) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z ∈ S₀,
      ‖fderivWithin ℝ (stripMap (Tw d).matrix) S₀ z‖ ≤ C' := by
    obtain ⟨Cc, hCc, h⟩ := (hTwC d).exists_globalFirstJetBound (B := rawProjBound D * max Bw' 0)
      (raw_straightC_coordinate_smooth C w.map w.smooth d) (Tw d).smooth (by positivity)
      (fun z hz ↦ (norm_fderivWithin_straight_raw_le C w.map w.smooth d hz).trans
        (mul_le_mul (norm_rawProj_le d) ((hBw' z hz).trans (le_max_left _ _)) (norm_nonneg _) hπ))
    exact ⟨Cc, hCc, h⟩
  have hF (d : D) : SpliceFixed (Tw d) (Tu d) (x.val chordStart d)
      (unitOrtho (x.val chordStart d)) := by
    refine spliceFixed_of_ends (Tw d) (Tu d) (fun t ↦ ?_) (fun t ↦ ?_)
    · rw [stripSphereCoordinate_apply_eq]
      change C.back (t : ℝ) (w.map (chordFinish, t)) d = _
      rw [w.atInput t, C.back_chord]
    · rw [stripSphereCoordinate_apply_eq]
      change C.back (t : ℝ) (u.map (chordStart, t)) d = _
      rw [u.atOutput t, C.back_chord]
  obtain ⟨Cspl, hCspl0, hCspl⟩ := exists_splicedRotationField_bound F.toRotationFamily hTwB hTuB hF
  obtain ⟨Cun, hCun0, hCun⟩ := F.exists_unstraight_bound
  choose η hη R₁ hW using fun d : D ↦ exists_window_control (hF d) one_pos
  have hclose : ∀ᶠ R : ℝ in atTop, ∀ d, ∀ z ∈ S₀, |z.1 - R / 2| ≤ 1 →
      dist (stripMap (C.straightC (positiveBreakingPreglue C w u R)) z) (x.val chordStart) ≤ η d :=
    eventually_all.2 fun d ↦ eventually_positive_neck_close C w u hcol (hη d)
  have hR₁ : ∀ᶠ R : ℝ in atTop, ∀ d, R₁ d ≤ R / 2 :=
    eventually_all.2 fun d ↦ (eventually_ge_atTop (2 * R₁ d)).mono fun R hR ↦ by linarith
  obtain ⟨R₀, hR₀⟩ := exists_positiveBreakingPreglueAt C w u hcol
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((eventually_ge_atTop R₀).and (hB₁.and (hclose.and hR₁)))
  let start := max S R₀
  have hst (R : ℝ) (hR : start ≤ R) := hS R ((le_max_left _ _).trans hR)
  have hAt : PositiveBreakingPreglueAt C w u start := hR₀.mono (le_max_right _ _)
  have hN (R : ℝ) (hR : start ≤ R) : NeckSplice (C.straightC (positiveBreakingPreglue C w u R))
      (C.straightC w.map) (C.straightC u.map) R (R / 2) := by
    have hA := hAt.at_length R hR
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun d ↦ ?_⟩
    · change C.back (q.2 : ℝ) (positiveBreakingPreglue C w u R q) =
        C.back (q.2 : ℝ) (w.map (lengthShift (R / 2 - R / 2) q.1, q.2))
      rw [hA.central_compact q hq, sub_self, lengthShift_zero]
    · change C.back (q.2 : ℝ) (positiveBreakingPreglue C w u R q) =
        C.back (q.2 : ℝ) (u.map (lengthShift (-(R / 2) - R / 2) q.1, q.2))
      rw [hA.beyond_compact q hq, compactStripShift_apply,
        show -(R / 2) - R / 2 = -R by ring]
    · refine ((rawProj d).contDiff.comp_contDiffOn
        (contDiffOn_straight_ambient C incl _ hA.smooth)).congr fun z hz ↦ ?_
      simp only [Function.comp_apply, incl, rawProj_sphereIncl, C.stripMap_straightC _ hz]
  have hG (R : ℝ) (hR : start ≤ R) (d : D) :
      (neckSpliceData (hN R hR) d).Good (Tw d) (Tu d) (x.val chordStart d)
        (unitOrtho (x.val chordStart d)) := by
    refine (hW d (neckSpliceData (hN R hR) d) ?_ ?_).1
    · rw [neckSpliceData_R]
      exact (hst R hR).2.2.2 d
    · exact neckSpliceData_close (hN R hR) d (fun z hz hz1 ↦ (hst R hR).2.2.1 d z hz hz1)
  let ρ := F.toRotationFamily
  let field : ∀ R, start ≤ R → RotationField (positiveBreakingPreglue C w u R) :=
    fun R hR ↦ splicedRotationField ρ (hN R hR) hF (hG R hR) (F.raw_straightC _)
  have hYbound (R : ℝ) (hR : start ≤ R) (d : D) (z : Point) (hz : z ∈ S₀) :
      ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (C.straightC (positiveBreakingPreglue C w u R)) z d))
        S₀ z‖ ≤ rawProjBound D * max B₁ 0 :=
    (norm_fderivWithin_straightC_raw_le C _ (hAt.at_length R hR).smooth d hz).trans
      (mul_le_mul (norm_rawProj_le d) (((hst R hR).2.1 z hz).trans (le_max_left _ _))
        (norm_nonneg _) hπ)
  refine ⟨{
    Tw := Tw
    Tu := Tu
    start := start
    start_at := hAt
    mapBound := Cun * (1 + max B₁ 0)
    map_bound := fun R hR z hz ↦ ?_
    field := field
    frameBound := Cspl * (rawProjBound D * max B₁ 0 + 1)
    field_bound := fun R hR z hz ↦ hCspl _ _ R _ (hN R hR) (hG R hR) (F.raw_straightC _) z hz _
      (by positivity) fun d ↦ hYbound R hR d z hz
    leftAlign := fun R hR ↦ ContinuationBreakingFrames.leftAlign ρ (hN R hR) hF (hG R hR)
    leftAlign_mem := fun R hR d ↦ ContinuationBreakingFrames.leftAlign_mem ρ (hN R hR) hF (hG R hR) d
    field_left := fun R hR d z hz hzl ↦ ?_
    rightAlign := fun R hR ↦ ContinuationBreakingFrames.rightAlign ρ (hN R hR) hF (hG R hR)
    rightAlign_mem := fun R hR d ↦
      ContinuationBreakingFrames.rightAlign_mem ρ (hN R hR) hF (hG R hR) d
    field_right := fun R hR d z hz hzr ↦ ?_
    Tu_certified := hTuC
    Tw_certified := hTwC }⟩
  · have hd : DifferentiableWithinAt ℝ (fun z ↦ incl (C.straight (positiveBreakingPreglue C w u R) z))
        S₀ z := ((contDiffOn_straight_ambient C incl _ (hAt.at_length R hR).smooth).differentiableOn
          (by simp)) z hz
    refine (hCun _ z hz hd).trans (mul_le_mul_of_nonneg_left ?_ hCun0)
    linarith [((hst R hR).2.1 z hz).trans (le_max_left B₁ 0)]
  · have h := splicedRotationField_matrix_left ρ (hN R hR) hF (hG R hR) (F.raw_straightC _) d hz
      (by linarith)
    rwa [show z.1 + (R / 2 - R / 2) = z.1 by ring, Prod.mk.eta] at h
  · have h := splicedRotationField_matrix_right ρ (hN R hR) hF (hG R hR) (F.raw_straightC _) d hz
      (by linarith)
    rwa [show z.1 + (-(R / 2) - R / 2) = z.1 - R by ring] at h

end Positive

end JainFirst.Unconditional.ContinuationBreakingFrames
