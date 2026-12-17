module

public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingFlow
public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
import all JainFirst.TiltedTorusRotations
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift

/-!
# Ambient frames on the noncompact edge-first ambient from rotation fields (roadmap R5)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
moving constructor `selectedMoving` (agent `cbf-m`).

The published moving K-chart frame (`exists_planarGauge_fullAmbientFrameBounded_of_actualEndJets`)
is the product of the CONSTANT identity frame of the planar factor `ℂ`
(`cobordismFixedBoundary_complexFrame`), two round frames of the trace spheres and the product frame
of the remaining darts. Here the same product frame is built from ONE rotation field of the sphere
part `sphereCoordsC v` (index `Bool ⊕ D`), so that every frame feature lies in one compact set fixed
before the neck length:

* `frameOfActual`: an ambient frame from a smooth matrix field that is pointwise an actual frame;
* `actualFrameFeature_prod`, `actualFrameFeature_complex`, `actualFrameFeature_single`: actual frame
  features of products, of the planar factor and of a rotated round sphere;
* `movingAssemble p Ms`: the frame matrix `id_ℂ × (read p₀ M₀ × read p₁ M₁) × readMap p_D M_D` (smooth in
  the rotations), `movingPos p c Ms`: the rotated position, `movingFeatures p Kc`: the compact set of
  these features over `t ∈ [0,1]`, planar positions in a compact `Kc` and rotations in `SO(3)`; every one
  of them is an ACTUAL frame feature of the full ambient inclusion (`actualFrameFeature_movingFeatures`);
* `movingAmbientFrame v RF`: the ambient frame of a map `v` of the edge-first ambient from a rotation
  field `RF` of its sphere part; its features lie in `movingFeatures` (`movingFeature_mem`) and its
  matrix has strip derivative `≤ C · ‖D RF‖` with `C` depending only on the midpoint value
  (`exists_movingAmbientFrame_bound`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt uniqueDiffOn_closedStrip'
  norm_le_three_of_mem)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R²" => (EuclideanSpace ℝ (Fin 2))
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "S₀" => Floer.closedStrip
local notation "mid" => stripTransportMidpoint
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)

/-! ## Frames from pointwise actual matrices -/

section Actual

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- An ambient frame from a smooth matrix field which is at every point the differential of the
embedding composed with SOME linear isomorphism onto the tangent space. -/
def frameOfActual (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (v : C(Square, M))
    (A : C(Square, E →L[ℝ] W))
    (hA : ∀ q, ∃ e : E ≃L[ℝ] TangentSpace I (v q), ∀ w, A q w = mfderiv I 𝓘(ℝ, W) i (v q) (e w))
    (hs : ContDiffOn ℝ ∞ (fun z : Point ↦ A (stripParameter z.1, chordParameter z.2)) S₀) :
    CobordismFixedBoundaryAmbientFrame i v where
  frame q := Classical.choose (hA q)
  matrix := A
  matrix_eq q := Classical.choose_spec (hA q)
  matrix_smooth := hs

theorem frameOfActual_matrix (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (v : C(Square, M))
    (A : C(Square, E →L[ℝ] W))
    (hA : ∀ q, ∃ e : E ≃L[ℝ] TangentSpace I (v q), ∀ w, A q w = mfderiv I 𝓘(ℝ, W) i (v q) (e w))
    (hs : ContDiffOn ℝ ∞ (fun z : Point ↦ A (stripParameter z.1, chordParameter z.2)) S₀) :
    (frameOfActual i v A hA hs).matrix = A := rfl

end Actual

section Features

variable {E E' W W' H H' M M' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold J ∞ M']

/-- **Actual frame features of a product.** -/
theorem actualFrameFeature_prod (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (j : SmoothEmbedding J 𝓘(ℝ, W') ∞ M' W') {t : ℝ} {a : W} {A : E →L[ℝ] W} {b : W'}
    {B : E' →L[ℝ] W'}
    (ha : ActualFrameFeature i ((t, a, A) : CobordismFixedBoundaryFeatures E W))
    (hb : ActualFrameFeature j ((t, b, B) : CobordismFixedBoundaryFeatures E' W')) :
    ActualFrameFeature (cobordismFixedBoundary_prodAmbient i j)
      ((t, (a, b), A.prodMap B) : CobordismFixedBoundaryFeatures (E × E') (W × W')) := by
  obtain ⟨x, hx, e, he⟩ := ha
  obtain ⟨y, hy, e', he'⟩ := hb
  have hc' : ⇑(cobordismFixedBoundary_prodAmbient i j) = Prod.map i j := by
    funext z
    simp [Prod.map]
  refine ⟨(x, y), ?_, e.prodCongr e', fun v ↦ ?_⟩
  · rw [hc']
    exact Prod.ext hx hy
  · change (A.prodMap B) v = (mfderiv (I.prod J) 𝓘(ℝ, W × W')
      (cobordismFixedBoundary_prodAmbient i j) (x, y) ((e v.1, e' v.2)) : W × W')
    rw [hc', cobordismFixedBoundary_prodDerivative]
    exact Prod.ext (he v.1) (he' v.2)

end Features

/-- The planar factor: its features `(t, c, id)` are actual. -/
theorem actualFrameFeature_complex (t : ℝ) (c : ℂ) :
    ActualFrameFeature (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ))
      ((t, c, ContinuousLinearMap.id ℝ ℂ) : CobordismFixedBoundaryFeatures ℂ ℂ) := by
  refine ⟨c, by rw [SmoothEmbedding.coe_id]; rfl, (tangentSpaceCastModel 𝓘(ℝ, ℂ) c).symm,
    fun v ↦ ?_⟩
  rw [SmoothEmbedding.coe_id, mfderiv_id]
  rfl

/-- A rotated round sphere: the features `(t, M·p, read p M)` are actual for `M ∈ SO(3)`. -/
theorem actualFrameFeature_single (t : ℝ) (p : UnitSphere) {M : M₃} (hM : M ∈ SO₃) :
    ActualFrameFeature cobordismFixedBoundary_sphereInclusion
      ((t, (eL).symm (M *ᵥ rawPt p), continuationRetainedReadRotation p M) :
        CobordismFixedBoundaryFeatures R² Vec3) := by
  let g : SO₃ := ⟨M, hM⟩
  let r := TiltedTorus.sphereRotation g
  have hcoe : ⇑cobordismFixedBoundary_sphereInclusion = ((↑) : UnitSphere → Vec3) := by
    simp only [cobordismFixedBoundary_sphereInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hpos : (r p : Vec3) = (eL).symm (M *ᵥ rawPt p) := by
    apply (eL).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact TiltedTorus.sphereRotation_coordinates g p
  let e : R² ≃L[ℝ] TangentSpace (𝓡 2) (r p) :=
    (tangentSpaceCastModel (𝓡 2) p).symm.trans (r.mfderivToContinuousLinearEquiv (by simp) p)
  refine ⟨r p, by rw [hcoe]; exact hpos, e, fun v ↦ ?_⟩
  apply ofLp_injective (p := 2)
  rw [continuationRetainedReadRotation_apply, hcoe]
  have he : (e v : R²) = mfderiv (𝓡 2) (𝓡 2) r p v := by
    change ((r.mfderivToContinuousLinearEquiv (by simp) p) ((tangentSpaceCastModel (𝓡 2) p).symm v) :
      R²) = _
    exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _
  have hb (y : UnitSphere) (w : R²) :
      ofLp (mfderiv (𝓡 2) 𝓘(ℝ, Vec3) ((↑) : UnitSphere → Vec3) y w : Vec3) =
        sphereRawTangent y w := by
    rw [sphereRawTangent, mvfderiv_apply_eq_mfderiv_apply]
  rw [hb, he]
  exact (sphereRawTangent_sphereRotation g p v).symm

/-! ## The compact set of moving frame features -/

section Moving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

local instance movingFrameBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingFrameBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance

/-- The frame matrix of the edge-first ambient from rotations of the sphere part: the identity on
the planar factor, the read rotations on the two trace spheres and on the remaining darts. -/
def movingAssemble (p : Bool ⊕ D → UnitSphere) (Ms : Bool ⊕ D → M₃) : Fibre →L[ℝ] Amb :=
  ContinuousLinearMap.prodMapL ℝ (ℂ × (R² × R²)) (ℂ × (Vec3 × Vec3)) (D → R²) (D → Vec3)
    (ContinuousLinearMap.prodMapL ℝ ℂ ℂ (R² × R²) (Vec3 × Vec3)
      (ContinuousLinearMap.id ℝ ℂ,
        ContinuousLinearMap.prodMapL ℝ R² Vec3 R² Vec3
          (continuationRetainedReadRotation (p (.inl false)) (Ms (.inl false)),
            continuationRetainedReadRotation (p (.inl true)) (Ms (.inl true)))),
      RotationField.readMap (fun d ↦ p (.inr d)) (fun d ↦ Ms (.inr d)))

theorem movingAssemble_eq (p : Bool ⊕ D → UnitSphere) (Ms : Bool ⊕ D → M₃) :
    movingAssemble p Ms = ((ContinuousLinearMap.id ℝ ℂ).prodMap
      ((continuationRetainedReadRotation (p (.inl false)) (Ms (.inl false))).prodMap
        (continuationRetainedReadRotation (p (.inl true)) (Ms (.inl true))))).prodMap
      (RotationField.readMap (fun d ↦ p (.inr d)) (fun d ↦ Ms (.inr d))) := rfl

theorem contDiff_movingAssemble (p : Bool ⊕ D → UnitSphere) :
    ContDiff ℝ ∞ (movingAssemble p) := by
  have h₀ : ContDiff ℝ ∞ (fun Ms : Bool ⊕ D → M₃ ↦
      continuationRetainedReadRotation (p (.inl false)) (Ms (.inl false))) :=
    (contDiff_continuationRetainedReadRotation _).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool ⊕ D ↦ M₃) (Sum.inl false)).contDiff
  have h₁ : ContDiff ℝ ∞ (fun Ms : Bool ⊕ D → M₃ ↦
      continuationRetainedReadRotation (p (.inl true)) (Ms (.inl true))) :=
    (contDiff_continuationRetainedReadRotation _).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool ⊕ D ↦ M₃) (Sum.inl true)).contDiff
  have hd : ContDiff ℝ ∞ (fun Ms : Bool ⊕ D → M₃ ↦
      RotationField.readMap (fun d ↦ p (.inr d)) (fun d ↦ Ms (.inr d))) :=
    (RotationField.readMap _).contDiff.comp (contDiff_pi.2 fun d ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool ⊕ D ↦ M₃) (Sum.inr d)).contDiff)
  have hs := (ContinuousLinearMap.prodMapL ℝ R² Vec3 R² Vec3).contDiff.comp (h₀.prodMk h₁)
  have hp := (ContinuousLinearMap.prodMapL ℝ ℂ ℂ (R² × R²) (Vec3 × Vec3)).contDiff.comp
    ((contDiff_const (c := ContinuousLinearMap.id ℝ ℂ)).prodMk hs)
  exact (ContinuousLinearMap.prodMapL ℝ (ℂ × (R² × R²)) (ℂ × (Vec3 × Vec3)) (D → R²)
    (D → Vec3)).contDiff.comp (hp.prodMk hd)

/-- The rotated position of the edge-first ambient. -/
def movingPos (p : Bool ⊕ D → UnitSphere) (c : ℂ) (Ms : Bool ⊕ D → M₃) : Amb :=
  ((c, ((eL).symm (Ms (.inl false) *ᵥ rawPt (p (.inl false))),
    (eL).symm (Ms (.inl true) *ᵥ rawPt (p (.inl true))))),
    rotPos (fun d ↦ p (.inr d)) (fun d ↦ Ms (.inr d)))

theorem continuous_movingPos (p : Bool ⊕ D → UnitSphere) :
    Continuous (fun x : ℂ × (Bool ⊕ D → M₃) ↦ movingPos p x.1 x.2) := by
  have h₀ : Continuous (fun x : ℂ × (Bool ⊕ D → M₃) ↦
      (eL).symm (x.2 (.inl false) *ᵥ rawPt (p (.inl false)))) :=
    (eL).symm.continuous.comp (((continuous_apply _).comp continuous_snd).matrix_mulVec
      continuous_const)
  have h₁ : Continuous (fun x : ℂ × (Bool ⊕ D → M₃) ↦
      (eL).symm (x.2 (.inl true) *ᵥ rawPt (p (.inl true)))) :=
    (eL).symm.continuous.comp (((continuous_apply _).comp continuous_snd).matrix_mulVec
      continuous_const)
  have hd : Continuous (fun x : ℂ × (Bool ⊕ D → M₃) ↦
      rotPos (fun d ↦ p (.inr d)) (fun d ↦ x.2 (.inr d))) :=
    (continuous_rotPos _).comp (continuous_pi fun d ↦ (continuous_apply _).comp continuous_snd)
  exact (continuous_fst.prodMk (h₀.prodMk h₁)).prodMk hd

/-- The moving frame feature `(t, rotated position, assembled matrix)`. -/
def movingFeature (p : Bool ⊕ D → UnitSphere) (x : ℝ × ℂ × (Bool ⊕ D → M₃)) : Base :=
  (x.1, movingPos p x.2.1 x.2.2, movingAssemble p x.2.2)

theorem continuous_movingFeature (p : Bool ⊕ D → UnitSphere) :
    Continuous (movingFeature p) :=
  continuous_fst.prodMk (((continuous_movingPos p).comp continuous_snd).prodMk
    ((contDiff_movingAssemble p).continuous.comp (continuous_snd.comp continuous_snd)))

/-- **Every moving feature with rotations in `SO(3)` is an actual frame feature** of the full
ambient inclusion. -/
theorem actualFrameFeature_movingFeature (p : Bool ⊕ D → UnitSphere) (t : ℝ) (c : ℂ)
    {Ms : Bool ⊕ D → M₃} (hMs : Ms ∈ rotationFamilies (Bool ⊕ D)) (ht : t ∈ Icc (0 : ℝ) 1) :
    ActualFrameFeature incl (movingFeature p (t, c, Ms)) := by
  have hd : ActualFrameFeature (cobordismFixedBoundary_sphereProductInclusion D)
      ((t, rotPos (fun d ↦ p (.inr d)) (fun d ↦ Ms (.inr d)),
        RotationField.readMap (fun d ↦ p (.inr d)) (fun d ↦ Ms (.inr d))) :
        CobordismFixedBoundaryFeatures (D → R²) (D → Vec3)) :=
    actualFrameFeature_rotationFeature _ ⟨(t, fun d ↦ Ms (.inr d)), ⟨ht, fun d ↦ hMs _⟩, rfl⟩
  have hs := actualFrameFeature_prod _ _ (actualFrameFeature_single t (p (.inl false))
    (hMs (.inl false))) (actualFrameFeature_single t (p (.inl true)) (hMs (.inl true)))
  have hp := actualFrameFeature_prod _ _ (actualFrameFeature_complex t c) hs
  exact actualFrameFeature_prod _ _ hp hd

/-- The compact set of moving features: `t ∈ [0,1]`, planar position in `Kc`, rotations in
`SO(3)`. -/
def movingFeatures (p : Bool ⊕ D → UnitSphere) (Kc : Set ℂ) : Set Base :=
  movingFeature p '' (Icc (0 : ℝ) 1 ×ˢ Kc ×ˢ rotationFamilies (Bool ⊕ D))

theorem isCompact_movingFeatures (p : Bool ⊕ D → UnitSphere) {Kc : Set ℂ} (hKc : IsCompact Kc) :
    IsCompact (movingFeatures p Kc) :=
  (isCompact_Icc.prod (hKc.prod isCompact_rotationFamilies)).image (continuous_movingFeature p)

theorem actualFrameFeature_movingFeatures (p : Bool ⊕ D → UnitSphere) (Kc : Set ℂ) {f : Base}
    (hf : f ∈ movingFeatures p Kc) : ActualFrameFeature incl f := by
  obtain ⟨⟨t, c, Ms⟩, ⟨ht, -, hMs⟩, rfl⟩ := hf
  exact actualFrameFeature_movingFeature p t c hMs ht

theorem exists_movingFeatures_norm_bound (p : Bool ⊕ D → UnitSphere) {Kc : Set ℂ}
    (hKc : IsCompact Kc) : ∃ Λ : ℝ, ∀ f ∈ movingFeatures p Kc, ‖f.2.2‖ ≤ Λ := by
  obtain ⟨C, hC⟩ := (isCompact_movingFeatures p hKc).exists_bound_of_continuousOn
    (f := fun f : Base ↦ f.2.2) (continuous_snd.comp continuous_snd).continuousOn
  exact ⟨C, hC⟩

/-! ## The ambient frame of a map from a rotation field of its sphere part -/

/-- The ambient position of a map whose sphere part is carried by a rotation field. -/
theorem incl_eq_movingPos (v : C(Square, Target)) (RF : RotationField (sphereCoordsC v))
    (q : Square) :
    incl (v q) = movingPos (sphereCoordsC v (mid, mid)) (v q).1.1 (RF.matrixMap q) := by
  rw [fullIncl_apply]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_
  · change ((v q).1.2.1 : Vec3) = (eL).symm (RF.matrixMap q (.inl false) *ᵥ
      rawPt (sphereCoordsC v (mid, mid) (.inl false)))
    apply (eL).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (RF.transport (.inl false) q).symm
  · change ((v q).1.2.2 : Vec3) = (eL).symm (RF.matrixMap q (.inl true) *ᵥ
      rawPt (sphereCoordsC v (mid, mid) (.inl true)))
    apply (eL).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (RF.transport (.inl true) q).symm
  · change cobordismFixedBoundary_sphereProductInclusion D (v q).2 =
      rotPos (fun d ↦ sphereCoordsC v (mid, mid) (.inr d)) (fun d ↦ RF.matrixMap q (.inr d))
    funext d
    apply (eL).injective
    simp only [rotPos, ContinuousLinearEquiv.apply_symm_apply, sphereIncl_apply]
    exact (RF.transport (.inr d) q).symm

/-- The matrix field of the moving frame. -/
def movingMatrix (v : C(Square, Target)) (RF : RotationField (sphereCoordsC v)) :
    C(Square, Fibre →L[ℝ] Amb) :=
  ⟨fun q ↦ movingAssemble (sphereCoordsC v (mid, mid)) (RF.matrixMap q),
    (contDiff_movingAssemble (sphereCoordsC v (mid, mid))).continuous.comp
      RF.matrixMap.continuous⟩

/-- **The ambient frame of a map of the edge-first ambient** from a rotation field of its sphere
part: identity on the planar factor, the rotations on the sphere factors. -/
def movingAmbientFrame (v : C(Square, Target)) (RF : RotationField (sphereCoordsC v)) :
    CobordismFixedBoundaryAmbientFrame incl v :=
  frameOfActual incl v (movingMatrix v RF)
    (fun q ↦ by
      obtain ⟨x, hx, e, he⟩ := actualFrameFeature_movingFeature (sphereCoordsC v (mid, mid))
        (q.2 : ℝ) (v q).1.1 (fun i ↦ RF.orthogonal i q) q.2.property
      have hxv : x = v q :=
        (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isEmbedding.injective
          (hx.trans (incl_eq_movingPos v RF q).symm)
      subst hxv
      exact ⟨e, he⟩)
    ((contDiff_movingAssemble (sphereCoordsC v (mid, mid))).comp_contDiffOn RF.matrixMap_smooth)

theorem movingAmbientFrame_matrix (v : C(Square, Target)) (RF : RotationField (sphereCoordsC v))
    (q : Square) :
    (movingAmbientFrame v RF).matrix q =
      movingAssemble (sphereCoordsC v (mid, mid)) (RF.matrixMap q) := rfl

/-- **The features of the moving frame lie in the fixed compact set**, as soon as the planar
positions lie in `Kc` and the midpoint sphere part is `p`. -/
theorem movingFeature_mem (v : C(Square, Target)) (RF : RotationField (sphereCoordsC v))
    {p : Bool ⊕ D → UnitSphere} (hmid : sphereCoordsC v (mid, mid) = p) {Kc : Set ℂ}
    (hKc : ∀ q, (v q).1.1 ∈ Kc) (q : Square) :
    cobordismFixedBoundaryFeature incl v (movingAmbientFrame v RF).matrix q ∈
      movingFeatures p Kc := by
  subst hmid
  refine ⟨((q.2 : ℝ), (v q).1.1, RF.matrixMap q),
    ⟨q.2.property, hKc q, fun i ↦ RF.orthogonal i q⟩, ?_⟩
  change ((q.2 : ℝ), movingPos (sphereCoordsC v (mid, mid)) (v q).1.1 (RF.matrixMap q),
    movingAssemble (sphereCoordsC v (mid, mid)) (RF.matrixMap q)) =
    ((q.2 : ℝ), incl (v q), (movingAmbientFrame v RF).matrix q)
  rw [incl_eq_movingPos v RF q]
  rfl

/-- **Uniform derivative bound of the moving frame matrix**: one constant, depending only on the
midpoint sphere part `p`. -/
theorem exists_movingAmbientFrame_bound (p : Bool ⊕ D → UnitSphere) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : C(Square, Target)) (RF : RotationField (sphereCoordsC v)),
      sphereCoordsC v (mid, mid) = p → ∀ z ∈ S₀,
        ‖fderivWithin ℝ (stripMap (movingAmbientFrame v RF).matrix) S₀ z‖ ≤
          C * ‖fderivWithin ℝ (stripMap RF.matrixMap) S₀ z‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_bound_of_compact (contDiff_movingAssemble p)
    (isCompact_rotationFamilies (D := Bool ⊕ D))
  refine ⟨C, hC0, fun v RF hmid z hz ↦ ?_⟩
  subst hmid
  have hdiff : DifferentiableWithinAt ℝ (stripMap RF.matrixMap) S₀ z :=
    (RF.matrixMap_smooth.differentiableOn (by simp) z hz).congr (fun _ _ ↦ rfl) rfl
  have heq : stripMap (movingAmbientFrame v RF).matrix =
      movingAssemble (sphereCoordsC v (mid, mid)) ∘ stripMap RF.matrixMap := rfl
  have hD := (((contDiff_movingAssemble (sphereCoordsC v (mid, mid))).differentiable (by simp)
    (stripMap RF.matrixMap z)).hasFDerivAt.comp_hasFDerivWithinAt z
      hdiff.hasFDerivWithinAt).fderivWithin (uniqueDiffOn_closedStrip' z hz)
  rw [heq, hD]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hC _ fun i ↦ RF.orthogonal i _) (norm_nonneg _))

end Moving

end JainFirst.Unconditional.ContinuationBreakingFrames
