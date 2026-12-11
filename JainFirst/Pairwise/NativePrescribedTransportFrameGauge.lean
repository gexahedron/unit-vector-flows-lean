module

public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrameGauge
public import JainFirst.Unconditional.ContinuationBreakingFrames.BreakingSplice
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment
import all JainFirst.Floer.StripDomain

/-!
# The prescribed straightened transport supplies the physical gauge inputs

The transport is an input, not a new choice.  Rotating that same transport
back by the original chord flow gives a genuine frame of the original
physical component.  Its global first-jet bound is derived from its
retained tail certificate and the actual component first-jet bound.

The other frame's derivative bound is projected from the retained
physical-feature certificate.  The final theorem therefore constructs
the weighted completed gauge without a new frame-bound or inverse
premise.  It does not identify independently chosen spatial tubes, and
the actual Hamiltonian coefficient identity is a separate attachment.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti WithLp
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeRelativeContinuationSection
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Native.Slice.Block (stripFibreJetField)
open JainFirst.Unconditional.StageGluing.Frames.Transport
  (rawPt transpose_mul_self_of_mem transpose_mem_of_mem)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R²" => (EuclideanSpace ℝ (Fin 2))
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "mid" => stripTransportMidpoint
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

section Prescribed

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {C : ChordFlowCoordinates P L₀ L₁ γ V}

/-- Rotate the prescribed straightened transport back to the same physical
component.  The constant final factor changes only its midpoint base. -/
def ChordRotationFlow.prescribedPhysicalRotationField
    (F : ChordRotationFlow C) (m : C(Square, D → UnitSphere))
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (C.straightC m) d)) :
    RotationField m where
  matrix d := ⟨
    fun q ↦ F.rot d (q.2 : ℝ) * (Tu d).matrix q * (F.rot d (mid : ℝ))ᵀ,
    (((F.smooth d).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).mul (Tu d).matrix.continuous).mul
        continuous_const⟩
  orthogonal d q := Submonoid.mul_mem _
    (Submonoid.mul_mem _ (F.mem d _) ((Tu d).orthogonal q))
    (transpose_mem_of_mem (F.mem d _))
  transport d q := by
    have hTu := (Tu d).transport q
    rw [stripSphereCoordinate_apply_eq, stripSphereCoordinate_apply_eq] at hTu
    have hCancel (x : Fin 3 → ℝ) :
        (F.rot d (mid : ℝ))ᵀ *ᵥ (F.rot d (mid : ℝ) *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, transpose_mul_self_of_mem (F.mem d _), Matrix.one_mulVec]
    change (F.rot d (q.2 : ℝ) * (Tu d).matrix q * (F.rot d (mid : ℝ))ᵀ) *ᵥ
      rawPt (m (mid, mid) d) = rawPt (m q d)
    rw [F.raw_straightC m (mid, mid) d]
    simp only [← Matrix.mulVec_mulVec, hCancel]
    rw [hTu]
    exact (F.raw_straightC m q d).symm
  smooth d := by
    have h := (((F.smooth d).comp contDiff_snd).contDiffOn.mul (Tu d).smooth).mul
      (contDiffOn_const (c := (F.rot d (mid : ℝ))ᵀ))
    exact h.congr fun z hz ↦ by
      change F.rot d (chordParameter z.2 : ℝ) *
          (Tu d).matrix (stripParameter z.1, chordParameter z.2) *
          (F.rot d (mid : ℝ))ᵀ =
        F.rot d z.2 * stripMap (Tu d).matrix z * (F.rot d (mid : ℝ))ᵀ
      rw [show (chordParameter z.2 : ℝ) = z.2 from
        congrArg Subtype.val (projIcc_of_mem zero_le_one hz), stripMap]

/-- The original certified transports and original map bound give the
matrix-derivative bound of the prescribed physical frame.  No transport
or frame is chosen again. -/
theorem ChordRotationFlow.prescribedPhysicalFrame_firstJetBound
    (F : ChordRotationFlow C) (m : C(Square, D → UnitSphere))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap m) Floer.closedStrip)
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (C.straightC m) d))
    (hTu : ∀ d, SphereStripCertifiedTails
      (stripSphereCoordinate (C.straightC m) d) (Tu d).matrix)
    {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w ↦ cobordismFixedBoundary_sphereProductInclusion D
        (stripMap m w)) Floer.closedStrip z‖ ≤ B) :
    ∃ BF ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap (F.prescribedPhysicalRotationField m Tu).ambientFrame.matrix)
        Floer.closedStrip z‖ ≤ BF := by
  classical
  have hUnique : UniqueDiffOn ℝ Floer.closedStrip := by
    have he : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
      Set.ext (fun z ↦ by simp [Floer.closedStrip])
    rw [he]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  obtain ⟨Bstraight, hStraight⟩ := F.exists_straight_bound m hm hB
  have hTransport (d : D) : ∃ Bd ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap (Tu d).matrix) Floer.closedStrip z‖ ≤ Bd := by
    obtain ⟨Bd, hBd, hBound⟩ := (hTu d).exists_globalFirstJetBound
      (B := rawProjBound D * max Bstraight 0)
      (raw_straightC_coordinate_smooth C m hm d) (Tu d).smooth (by
        exact mul_nonneg (rawProjBound_nonneg D) (le_max_right _ _))
      (fun z hz ↦ (norm_fderivWithin_straight_raw_le C m hm d hz).trans
        (mul_le_mul (norm_rawProj_le d)
          ((hStraight z hz).trans (le_max_left _ _))
          (norm_nonneg _) (rawProjBound_nonneg D)))
    exact ⟨Bd, hBd, hBound⟩
  let t : C(Square, ℝ) :=
    ⟨fun q ↦ (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  have htSmooth : ContDiffOn ℝ ∞ (stripMap t) Floer.closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have htBound (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ (stripMap t) Floer.closedStrip z‖ ≤
        ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
    let L := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hD : HasFDerivWithinAt (stripMap t) L Floer.closedStrip z :=
      (L.hasFDerivAt.hasFDerivWithinAt).congr
        (fun w hw ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hw))
        (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
    rw [hD.fderivWithin (hUnique z hz)]
  let RF := F.prescribedPhysicalRotationField m Tu
  have hRot (d : D) : ∃ Cd ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap (RF.matrix d)) Floer.closedStrip z‖ ≤ Cd := by
    obtain ⟨Bd, hBd, hTd⟩ := hTransport d
    obtain ⟨Bp, hBp, hPair⟩ := exists_nativeContinuation_prodMk_firstJetBound
      t (Tu d).matrix htSmooth (Tu d).smooth (norm_nonneg _) hBd htBound hTd
    let read (q : ℝ × M₃) : M₃ := F.rot d q.1 * q.2 * (F.rot d (mid : ℝ))ᵀ
    have hRead : ContDiff ℝ ∞ read :=
      (((F.smooth d).comp contDiff_fst).mul contDiff_snd).mul contDiff_const
    have hEq : stripMap (RF.matrix d) = read ∘ stripMap (t.prodMk (Tu d).matrix) := rfl
    rw [hEq]
    exact exists_nativeContinuation_comp_firstJetBound
      (t.prodMk (Tu d).matrix) read hRead (htSmooth.prodMk (Tu d).smooth) hBp hPair
  choose Cd hCd hRotD using hRot
  let sumC := ∑ d, Cd d
  have hSum : 0 ≤ sumC := Finset.sum_nonneg fun d _ ↦ hCd d
  have hProduct (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ (stripMap RF.matrixMap) Floer.closedStrip z‖ ≤ sumC := by
    let L (d : D) := fderivWithin ℝ (stripMap (RF.matrix d)) Floer.closedStrip z
    have hp : HasFDerivWithinAt (stripMap RF.matrixMap)
        (ContinuousLinearMap.pi L) Floer.closedStrip z := by
      apply hasFDerivWithinAt_pi.2
      intro d
      exact ((RF.smooth d).differentiableOn (by simp) z hz).hasFDerivWithinAt
    rw [hp.fderivWithin (hUnique z hz)]
    apply ContinuousLinearMap.opNorm_le_bound _ hSum
    intro v
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hSum (norm_nonneg _))]
    intro d
    have hd := Finset.single_le_sum (f := Cd) (fun d _ ↦ hCd d) (Finset.mem_univ d)
    exact ((L d).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((hRotD d z hz).trans hd) (norm_nonneg _))
  refine ⟨‖RotationField.readMap (m (mid, mid))‖ * sumC,
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg (RotationField.readMap (m (mid, mid))))
      hSum, fun z hz ↦ ?_⟩
  exact (RF.norm_fderivWithin_ambientFrame_matrix_le hz).trans
    (mul_le_mul_of_nonneg_left (hProduct z hz)
      (ContinuousLinearMap.opNorm_nonneg (RotationField.readMap (m (mid, mid)))))

end Prescribed

section Retained

variable {D : Type} [Fintype D]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {input output : C(ChordInterval, D → UnitSphere)}
  {u : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ R : ℝ}

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The retained physical-feature first jet already contains the actual
frame matrix first jet.  Projecting it does not add a frame-bound premise. -/
theorem retainedPhysicalGeometry_matrix_firstJetBound
    {C : FixedSphereProductReadout j₀ j₁ u δ R}
    (g : FixedSphereProductReadoutGeometry C) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap g.ambientFrame.matrix) Floer.closedStrip z‖ ≤ B := by
  have hUnique : UniqueDiffOn ℝ Floer.closedStrip := by
    have he : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
      Set.ext (fun z ↦ by simp [Floer.closedStrip])
    rw [he]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  obtain ⟨B, hB, hBound⟩ := g.physicalFeature_firstJetBound
  let L : CobordismFixedBoundaryFeatures (D → R²) (D → Vec3) →L[ℝ]
      ((D → R²) →L[ℝ] (D → Vec3)) :=
    (ContinuousLinearMap.snd ℝ (D → Vec3) ((D → R²) →L[ℝ] (D → Vec3))).comp
      (ContinuousLinearMap.snd ℝ ℝ ((D → Vec3) × ((D → R²) →L[ℝ] (D → Vec3))))
  let χ := stripMap (cobordismFixedBoundaryFeature
    (cobordismFixedBoundary_sphereProductInclusion D) u.map g.ambientFrame.matrix)
  have hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures
      (cobordismFixedBoundary_sphereProductInclusion D) u.map g.ambientFrame u.smooth
  have hEq : stripMap g.ambientFrame.matrix = L ∘ χ := rfl
  refine ⟨‖L‖ * B, mul_nonneg (ContinuousLinearMap.opNorm_nonneg L) hB,
    fun z hz ↦ ?_⟩
  have hd := L.hasFDerivAt.comp_hasFDerivWithinAt z
    ((hχ.differentiableOn (by simp) z hz).hasFDerivWithinAt)
  rw [hEq, hd.fderivWithin (hUnique z hz)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (hBound z hz) (ContinuousLinearMap.opNorm_nonneg L))

local instance prescribedFrameGaugeFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- For the actual original component and prescribed certified transport,
both geometric bounds are derived.  The resulting gauge keeps C, its
weight, the same component, the same embeddings and every transport
matrix; it assumes neither a completed inverse nor a gauge estimate. -/
theorem exists_retained_to_prescribedTransport_completedEquivalences
    {A₀ : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
    {γ : C(ChordInterval, D → UnitSphere)}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {coordinates : ChordFlowCoordinates A₀ L₀ L₁ γ V}
    (flow : ChordRotationFlow coordinates)
    {C : FixedSphereProductReadout j₀ j₁ u δ R}
    (g : FixedSphereProductReadoutGeometry C)
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC u.map) d))
    (hTu : ∀ d, SphereStripCertifiedTails
      (stripSphereCoordinate (coordinates.straightC u.map) d) (Tu d).matrix)
    (hEnd : ContinuationStripFullEndJets u δ) (hδ : 0 ≤ δ) :
    let F := (flow.prescribedPhysicalRotationField u.map Tu).ambientFrame
    let Q := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
    ∃ (forward : StripFibreMap C.planes Q) (reverse : StripFibreMap Q C.planes)
      (e : StripW1p δ C.planes 4 ≃L[ℝ] StripW1p δ Q 4)
      (t : StripLp (E := D → R²) 4 ≃L[ℝ] StripLp (E := D → R²) 4),
      forward.toFun = ambientFrameChange g.ambientFrame F ∧
      reverse.toFun = ambientFrameChange F g.ambientFrame ∧
      e.toContinuousLinearMap = forward.sourceMap δ 4 ∧
      e.symm.toContinuousLinearMap = reverse.sourceMap δ 4 ∧
      t.toContinuousLinearMap = forward.targetMap 4 ∧
      t.symm.toContinuousLinearMap = reverse.targetMap 4 ∧
      (∀ v : StripW1p δ C.planes 4, (e v).val =ᵐ[μStrip] fun z ↦
        stripFibreJetField (ambientFrameChange g.ambientFrame F) z (v.val z)) ∧
      (∀ f : StripLp (E := D → R²) 4, t f =ᵐ[μStrip] fun z ↦
        ambientFrameChange g.ambientFrame F z (f z)) := by
  obtain ⟨Bu, _, hu⟩ := global_firstJet_bound_of_continuationStripFullEndJets
    hEnd (cobordismFixedBoundary_sphereProductInclusion D)
    (cobordismFixedBoundary_sphereProductInclusion D).contMDiff
  obtain ⟨BF, _, hF⟩ := flow.prescribedPhysicalFrame_firstJetBound
    u.map u.smooth Tu hTu hu
  obtain ⟨BG, _, hG⟩ := retainedPhysicalGeometry_matrix_firstJetBound g
  dsimp only
  rw [g.planes_eq_original]
  exact exists_ambientFrame_completedEquivalences j₀ j₁ u.atLower u.atUpper
    g.ambientFrame (flow.prescribedPhysicalRotationField u.map Tu).ambientFrame
    BG BF hG hF δ hδ 4

end Retained

end JainFirst.Unconditional.ContinuationBreakingFrames
