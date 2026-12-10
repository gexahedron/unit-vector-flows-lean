module

public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment

/-!
# Exact exterior alignment of the retained moving continuation frames

For each sign and both original directions of the planar moving chart,
the endpoint point is read at the same signed translated strip coordinate
as in the paper. The actual sphere rotation fields have index Bool ⊕ D:
the two trace spheres and every original dart. Their retained constant
SO(3) factors cancel in relative rotations, so one endpoint anchor gives
one isometry on the whole exterior component window.

These conclusions concern any given original MovingFrames family. No
frame, endpoint, gauge, weight, source or tube radius is replaced. Neck
continuity is a separate property of the selected family.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "mid" => stripTransportMidpoint

/-- The original taper clock is constant in the longitudinal variable
on the negative end, with its exact direction-dependent value. -/
theorem negative_end_taperedGaugeClock (direction : Bool) (R : ℝ) (z : Point)
    (hleft : z.1 - R ≤ 0) :
    taperedGaugeClock direction (negativeEndSquare R z) =
      (1 - (chordParameter z.2 : ℝ)) * (if direction then 0 else 1) := by
  unfold taperedGaugeClock negativeEndSquare
  rw [movingBoundaryClock_nonpos direction hleft]

/-- The positive end uses the opposite original plateau value. -/
theorem positive_end_taperedGaugeClock (direction : Bool) (R : ℝ) (z : Point)
    (hright : 1 ≤ z.1 + R) :
    taperedGaugeClock direction (positiveEndSquare R z) =
      (1 - (chordParameter z.2 : ℝ)) * (if direction then 1 else 0) := by
  unfold taperedGaugeClock positiveEndSquare
  rw [movingBoundaryClock_one_le direction hright]

section Model

variable {D : Type} [Fintype D]

local notation "Fibre" => ((ℂ × (Plane × Plane)) × (D → Plane))
local notation "SphereFibre" => Bool ⊕ D → Plane
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- The two trace-sphere coordinates and the original dart coordinates. -/
def movingSphereModel (x : Fibre) : SphereFibre
  | .inl false => x.1.2.1
  | .inl true => x.1.2.2
  | .inr d => x.2 d

/-- Reindex the original product fibre, preserving its original norm. -/
def movingFibreReindex : Fibre ≃ₗᵢ[ℝ] (ℂ × SphereFibre) where
  toLinearEquiv :=
    { toFun := fun x ↦ (x.1.1, movingSphereModel x)
      invFun := fun x ↦ ((x.1, (x.2 (.inl false), x.2 (.inl true))),
        fun d ↦ x.2 (.inr d))
      left_inv := fun _ ↦ rfl
      right_inv := by
        intro x
        refine Prod.ext rfl (funext fun i ↦ ?_)
        rcases i with b | d
        · cases b <;> rfl
        · rfl
      map_add' := by
        intro x y
        refine Prod.ext rfl (funext fun i ↦ ?_)
        rcases i with b | d
        · cases b <;> rfl
        · rfl
      map_smul' := by
        intro c x
        refine Prod.ext rfl (funext fun i ↦ ?_)
        rcases i with b | d
        · cases b <;> rfl
        · rfl }
  norm_map' x := by
    change max ‖x.1.1‖ ‖movingSphereModel x‖ = ‖x‖
    apply le_antisymm
    · refine max_le ((norm_fst_le x.1).trans (norm_fst_le x)) ?_
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
      intro i
      rcases i with b | d
      · cases b
        · exact (norm_fst_le x.1.2).trans
            ((norm_snd_le x.1).trans (norm_fst_le x))
        · exact (norm_snd_le x.1.2).trans
            ((norm_snd_le x.1).trans (norm_fst_le x))
      · exact (norm_le_pi_norm x.2 d).trans (norm_snd_le x)
    · rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
      have hright : ‖movingSphereModel x‖ ≤ max ‖x.1.1‖ ‖movingSphereModel x‖ :=
        le_max_right _ _
      refine max_le (max_le (le_max_left _ _) (max_le ?_ ?_)) ?_
      · exact (norm_le_pi_norm (movingSphereModel x) (.inl false)).trans hright
      · exact (norm_le_pi_norm (movingSphereModel x) (.inl true)).trans hright
      · exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hright)).2
          fun d ↦ (norm_le_pi_norm (movingSphereModel x) (.inr d)).trans hright

/-- Lift the sphere comparison to the full original moving fibre.
The planar factor remains its given identity frame. -/
def movingSphereLift (Θ : SphereFibre ≃ₗᵢ[ℝ] SphereFibre) : Fibre ≃ₗᵢ[ℝ] Fibre :=
  let e : (ℂ × SphereFibre) ≃ₗᵢ[ℝ] (ℂ × SphereFibre) :=
    { (LinearEquiv.refl ℝ ℂ).prodCongr Θ.toLinearEquiv with
      norm_map' := by
        intro x
        change max ‖x.1‖ ‖Θ x.2‖ = max ‖x.1‖ ‖x.2‖
        rw [Θ.norm_map] }
  movingFibreReindex.trans (e.trans movingFibreReindex.symm)

theorem movingSphereLift_planar (Θ : SphereFibre ≃ₗᵢ[ℝ] SphereFibre) (x : Fibre) :
    (movingSphereLift Θ x).1.1 = x.1.1 := rfl

theorem movingSphereLift_spheres (Θ : SphereFibre ≃ₗᵢ[ℝ] SphereFibre) (x : Fibre) :
    movingSphereModel (movingSphereLift Θ x) = Θ (movingSphereModel x) := by
  funext i
  rcases i with b | d
  · cases b <;> rfl
  · rfl

/-- A sphere-frame comparison lifts to the exact full moving ambient frame. -/
theorem movingAssemble_sphereLift
    (p q : Bool ⊕ D → UnitSphere) (A B : Bool ⊕ D → M₃)
    (Θ : SphereFibre ≃ₗᵢ[ℝ] SphereFibre)
    (h : ∀ a, RotationField.readMap q B (Θ a) = RotationField.readMap p A a)
    (x : Fibre) :
    movingAssemble q B (movingSphereLift Θ x) = movingAssemble p A x := by
  have assembled (r : Bool ⊕ D → UnitSphere) (M : Bool ⊕ D → M₃) (y : Fibre) :
      movingAssemble r M y =
        ((y.1.1,
          ((RotationField.readMap r M (movingSphereModel y)) (.inl false),
            (RotationField.readMap r M (movingSphereModel y)) (.inl true))),
          fun d ↦ (RotationField.readMap r M (movingSphereModel y)) (.inr d)) := by
    rw [movingAssemble_eq]
    rfl
  rw [assembled q B (movingSphereLift Θ x), assembled p A x,
    movingSphereLift_planar, movingSphereLift_spheres, h (movingSphereModel x)]

end Model

section Moving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (Plane × Plane)) × (D → Plane))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW}
  {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

section Negative

variable {input : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- At the original exterior point, the negative preglue is literally
the same autonomous endpoint map. -/
theorem negative_moving_preglue_at_endPoint
    (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hplateau : z.1 - R ≤ -(R / 2) - 1) :
    negativeBreakingPreglue C w u R (negativeEndSquare R z) = stripMap u.map z := by
  have h := (T.preglue_at.at_length R hR).beyond
    (negativeEndPoint R z) (negativeEndPoint_closed R hz) hplateau
  have hshift : negativeEndPoint R z + (R, 0) = z := by
    ext <;> simp [negativeEndPoint]
  rw [hshift] at h
  exact h

/-- The actual negative rotation matrix is the fixed endpoint matrix
times its retained constant alignment. -/
theorem negative_moving_frame_at_endPoint
    (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hplateau : z.1 - R ≤ -(R / 2) - 1) (d : Bool ⊕ D) :
    (T.field R hR).matrix d (negativeEndSquare R z) =
      stripMap (T.Tu d).matrix z *
        T.leftAlign R hR d := by
  have h := T.frame_beyond R hR d (negativeEndPoint R z)
    (negativeEndPoint_closed R hz) hplateau
  simpa only [negativeEndPoint, negativeEndSquare, sub_add_cancel] using h

/-- The same endpoint point has the same physical value at any two
original admissible negative necks. -/
theorem negative_moving_end_anchor_eq
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ : Point) (hz₀ : z₀ ∈ Floer.closedStrip)
    (hR₀ : z₀.1 - R ≤ -(R / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1) :
    negativeBreakingPreglue C w u R (negativeEndSquare R z₀) =
      negativeBreakingPreglue C w u S (negativeEndSquare S z₀) :=
  (negative_moving_preglue_at_endPoint T R hR z₀ hz₀ hR₀).trans
    (negative_moving_preglue_at_endPoint T S hS z₀ hz₀ hS₀).symm

/-- The relative exterior matrices agree exactly across negative necks.
The actual retained alignments cancel; their equality is not assumed. -/
theorem negative_moving_end_frame_ratio
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : z₀.1 - R ≤ -(R / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1)
    (hRz : z.1 - R ≤ -(R / 2) - 1)
    (hSz : z.1 - S ≤ -(S / 2) - 1) :
    ∀ d : Bool ⊕ D,
      (T.field S hS).matrix d (negativeEndSquare S z) *
          ((T.field S hS).matrix d (negativeEndSquare S z₀))ᵀ =
        (T.field R hR).matrix d (negativeEndSquare R z) *
          ((T.field R hR).matrix d (negativeEndSquare R z₀))ᵀ := by
  intro d
  rw [negative_moving_frame_at_endPoint T S hS z hz hSz d,
    negative_moving_frame_at_endPoint T S hS z₀ hz₀ hS₀ d,
    negative_moving_frame_at_endPoint T R hR z hz hRz d,
    negative_moving_frame_at_endPoint T R hR z₀ hz₀ hR₀ d]
  rw [rotation_rightFactor_ratio _ _ _
      (T.leftAlign_mem S hS d),
    rotation_rightFactor_ratio _ _ _
      (T.leftAlign_mem R hR d)]

/-- The constant isometry from the current negative model fibre to the
reference neck's model fibre, fixed by the same endpoint anchor. -/
def negativeMovingSphereComparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S) (z₀ : Point) :
    (Bool ⊕ D → EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] (Bool ⊕ D → EuclideanSpace ℝ (Fin 2)) :=
  rotationModelComparison (T.field R hR)
    (T.field S hS)
    (negativeEndSquare R z₀) (negativeEndSquare S z₀)

/-- The single anchor isometry intertwines the actual negative ambient
frames at every admitted exterior support point. -/
theorem negative_moving_sphere_comparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : z₀.1 - R ≤ -(R / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1)
    (hRz : z.1 - R ≤ -(R / 2) - 1)
    (hSz : z.1 - S ≤ -(S / 2) - 1)
    (v : Bool ⊕ D → EuclideanSpace ℝ (Fin 2)) :
    (T.field S hS).ambientFrame.matrix (negativeEndSquare S z)
        (negativeMovingSphereComparison T R S hR hS z₀ v) =
      (T.field R hR).ambientFrame.matrix (negativeEndSquare R z) v :=
  ambient_rotationModelComparison_of_ratio
    (T.field R hR) (T.field S hS)
    (negativeEndSquare R z₀) (negativeEndSquare S z₀)
    (negativeEndSquare R z) (negativeEndSquare S z)
    (congrArg sphereCoords (negative_moving_end_anchor_eq T R S hR hS z₀ hz₀ hR₀ hS₀))
    (negative_moving_end_frame_ratio T R S hR hS z₀ z hz₀ hz hR₀ hS₀ hRz hSz) v

/-- The single anchor isometry on the full original moving fibre. -/
def negativeMovingEndComparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S) (z₀ : Point) :
    Fibre ≃ₗᵢ[ℝ] Fibre :=
  movingSphereLift (negativeMovingSphereComparison T R S hR hS z₀)

/-- Exact comparison of the retained full moving-frame feature, for
either value of the original direction Bool. -/
theorem negative_moving_end_ambient_comparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : z₀.1 - R ≤ -(R / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1)
    (hRz : z.1 - R ≤ -(R / 2) - 1)
    (hSz : z.1 - S ≤ -(S / 2) - 1) (v : Fibre) :
    ((T.frames S hS).features (negativeEndSquare S z)).2.2.2.2
        (negativeMovingEndComparison T R S hR hS z₀ v) =
      ((T.frames R hR).features (negativeEndSquare R z)).2.2.2.2 v := by
  rw [T.features_frame S hS, T.features_frame R hR]
  apply movingAssemble_sphereLift
  intro a
  have h := negative_moving_sphere_comparison T R S hR hS z₀ z
    hz₀ hz hR₀ hS₀ hRz hSz a
  change RotationField.readMap
      (sphereCoords (negativeBreakingPreglue C w u S (mid, mid)))
      ((T.field S hS).matrixMap (negativeEndSquare S z))
      (negativeMovingSphereComparison T R S hR hS z₀ a) =
    RotationField.readMap
      (sphereCoords (negativeBreakingPreglue C w u R (mid, mid)))
      ((T.field R hR).matrixMap (negativeEndSquare R z)) a at h
  rw [T.preglue_mid S hS, T.preglue_mid R hR] at h
  exact h

/-- The literal planar-gauge pullback of the original negative
preglue equals the fixed endpoint pullback, including the original taper. -/
theorem negative_moving_pullback_at_endPoint
    (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hplateau : z.1 - R ≤ -(R / 2) - 1) :
    planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R)
        (negativeEndSquare R z) =
      planarGaugeMotion W (-((1 - (chordParameter z.2 : ℝ)) *
        (if forward then 0 else 1))) (stripMap u.map z) := by
  have hfour := T.preglue_at.four_le
  have hleft : z.1 - R ≤ 0 := by linarith
  change planarGaugeMotion W (-taperedGaugeClock forward (negativeEndSquare R z))
      (negativeBreakingPreglue C w u R (negativeEndSquare R z)) = _
  rw [negative_end_taperedGaugeClock forward R z hleft,
    negative_moving_preglue_at_endPoint T R hR z hz hplateau]

/-- The original pullback centres agree exactly at the same endpoint
coordinate for any two admitted negative necks. -/
theorem negative_moving_pullback_comparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z : Point) (hz : z ∈ Floer.closedStrip)
    (hRz : z.1 - R ≤ -(R / 2) - 1)
    (hSz : z.1 - S ≤ -(S / 2) - 1) :
    planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u S)
        (negativeEndSquare S z) =
      planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R)
        (negativeEndSquare R z) := by
  rw [negative_moving_pullback_at_endPoint T S hS z hz hSz,
    negative_moving_pullback_at_endPoint T R hR z hz hRz]

/-- The gauge pushforward reads the same taper on both negative ends. -/
theorem negative_moving_taper_comparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S) (z : Point)
    (hRz : z.1 - R ≤ -(R / 2) - 1)
    (hSz : z.1 - S ≤ -(S / 2) - 1) :
    taperedGaugeClock forward (negativeEndSquare S z) =
      taperedGaugeClock forward (negativeEndSquare R z) := by
  have hfour := T.preglue_at.four_le
  rw [negative_end_taperedGaugeClock forward S z (by linarith),
    negative_end_taperedGaugeClock forward R z (by linarith)]

end Negative

section Positive

variable {output : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- At the original exterior point, the positive preglue is literally
the same autonomous endpoint map. -/
theorem positive_moving_preglue_at_endPoint
    (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hplateau : R / 2 + 1 ≤ z.1 + R) :
    positiveBreakingPreglue C w u R (positiveEndSquare R z) = stripMap u.map z := by
  have h := (T.preglue_at.at_length R hR).beyond
    (positiveEndPoint R z) (positiveEndPoint_closed R hz) hplateau
  have hshift : positiveEndPoint R z - (R, 0) = z := by
    ext <;> simp [positiveEndPoint]
  rw [hshift] at h
  exact h

/-- The actual positive rotation matrix is the fixed endpoint matrix
times its retained constant alignment. -/
theorem positive_moving_frame_at_endPoint
    (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hplateau : R / 2 + 1 ≤ z.1 + R) (d : Bool ⊕ D) :
    (T.field R hR).matrix d (positiveEndSquare R z) =
      stripMap (T.Tu d).matrix z *
        T.rightAlign R hR d := by
  have h := T.frame_beyond R hR d (positiveEndPoint R z)
    (positiveEndPoint_closed R hz) hplateau
  simpa only [positiveEndPoint, positiveEndSquare, add_sub_cancel_right] using h

/-- The same endpoint point has the same physical value at any two
original admissible positive necks. -/
theorem positive_moving_end_anchor_eq
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ : Point) (hz₀ : z₀ ∈ Floer.closedStrip)
    (hR₀ : R / 2 + 1 ≤ z₀.1 + R)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S) :
    positiveBreakingPreglue C w u R (positiveEndSquare R z₀) =
      positiveBreakingPreglue C w u S (positiveEndSquare S z₀) :=
  (positive_moving_preglue_at_endPoint T R hR z₀ hz₀ hR₀).trans
    (positive_moving_preglue_at_endPoint T S hS z₀ hz₀ hS₀).symm

/-- The relative exterior matrices agree exactly across positive necks,
on the same original exterior support and with all alignments retained. -/
theorem positive_moving_end_frame_ratio
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : R / 2 + 1 ≤ z₀.1 + R)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S)
    (hRz : R / 2 + 1 ≤ z.1 + R)
    (hSz : S / 2 + 1 ≤ z.1 + S) :
    ∀ d : Bool ⊕ D,
      (T.field S hS).matrix d (positiveEndSquare S z) *
          ((T.field S hS).matrix d (positiveEndSquare S z₀))ᵀ =
        (T.field R hR).matrix d (positiveEndSquare R z) *
          ((T.field R hR).matrix d (positiveEndSquare R z₀))ᵀ := by
  intro d
  rw [positive_moving_frame_at_endPoint T S hS z hz hSz d,
    positive_moving_frame_at_endPoint T S hS z₀ hz₀ hS₀ d,
    positive_moving_frame_at_endPoint T R hR z hz hRz d,
    positive_moving_frame_at_endPoint T R hR z₀ hz₀ hR₀ d]
  rw [rotation_rightFactor_ratio _ _ _
      (T.rightAlign_mem S hS d),
    rotation_rightFactor_ratio _ _ _
      (T.rightAlign_mem R hR d)]

/-- The constant isometry from the current positive model fibre to the
reference neck's model fibre, fixed by the same endpoint anchor. -/
def positiveMovingSphereComparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S) (z₀ : Point) :
    (Bool ⊕ D → EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] (Bool ⊕ D → EuclideanSpace ℝ (Fin 2)) :=
  rotationModelComparison (T.field R hR)
    (T.field S hS)
    (positiveEndSquare R z₀) (positiveEndSquare S z₀)

/-- The single anchor isometry intertwines the actual positive ambient
frames at every admitted exterior support point. -/
theorem positive_moving_sphere_comparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : R / 2 + 1 ≤ z₀.1 + R)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S)
    (hRz : R / 2 + 1 ≤ z.1 + R)
    (hSz : S / 2 + 1 ≤ z.1 + S)
    (v : Bool ⊕ D → EuclideanSpace ℝ (Fin 2)) :
    (T.field S hS).ambientFrame.matrix (positiveEndSquare S z)
        (positiveMovingSphereComparison T R S hR hS z₀ v) =
      (T.field R hR).ambientFrame.matrix (positiveEndSquare R z) v :=
  ambient_rotationModelComparison_of_ratio
    (T.field R hR) (T.field S hS)
    (positiveEndSquare R z₀) (positiveEndSquare S z₀)
    (positiveEndSquare R z) (positiveEndSquare S z)
    (congrArg sphereCoords (positive_moving_end_anchor_eq T R S hR hS z₀ hz₀ hR₀ hS₀))
    (positive_moving_end_frame_ratio T R S hR hS z₀ z hz₀ hz hR₀ hS₀ hRz hSz) v

/-- The single anchor isometry on the full original moving fibre. -/
def positiveMovingEndComparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S) (z₀ : Point) :
    Fibre ≃ₗᵢ[ℝ] Fibre :=
  movingSphereLift (positiveMovingSphereComparison T R S hR hS z₀)

/-- Exact comparison of the retained full moving-frame feature, for
either value of the original direction Bool. -/
theorem positive_moving_end_ambient_comparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : R / 2 + 1 ≤ z₀.1 + R)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S)
    (hRz : R / 2 + 1 ≤ z.1 + R)
    (hSz : S / 2 + 1 ≤ z.1 + S) (v : Fibre) :
    ((T.frames S hS).features (positiveEndSquare S z)).2.2.2.2
        (positiveMovingEndComparison T R S hR hS z₀ v) =
      ((T.frames R hR).features (positiveEndSquare R z)).2.2.2.2 v := by
  rw [T.features_frame S hS, T.features_frame R hR]
  apply movingAssemble_sphereLift
  intro a
  have h := positive_moving_sphere_comparison T R S hR hS z₀ z
    hz₀ hz hR₀ hS₀ hRz hSz a
  change RotationField.readMap
      (sphereCoords (positiveBreakingPreglue C w u S (mid, mid)))
      ((T.field S hS).matrixMap (positiveEndSquare S z))
      (positiveMovingSphereComparison T R S hR hS z₀ a) =
    RotationField.readMap
      (sphereCoords (positiveBreakingPreglue C w u R (mid, mid)))
      ((T.field R hR).matrixMap (positiveEndSquare R z)) a at h
  rw [T.preglue_mid S hS, T.preglue_mid R hR] at h
  exact h

/-- The literal planar-gauge pullback of the original positive
preglue equals the fixed endpoint pullback, including the original taper. -/
theorem positive_moving_pullback_at_endPoint
    (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hplateau : R / 2 + 1 ≤ z.1 + R) :
    planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R)
        (positiveEndSquare R z) =
      planarGaugeMotion W (-((1 - (chordParameter z.2 : ℝ)) *
        (if forward then 1 else 0))) (stripMap u.map z) := by
  have hfour := T.preglue_at.four_le
  have hright : 1 ≤ z.1 + R := by linarith
  change planarGaugeMotion W (-taperedGaugeClock forward (positiveEndSquare R z))
      (positiveBreakingPreglue C w u R (positiveEndSquare R z)) = _
  rw [positive_end_taperedGaugeClock forward R z hright,
    positive_moving_preglue_at_endPoint T R hR z hz hplateau]

/-- The original pullback centres agree exactly at the same endpoint
coordinate for any two admitted positive necks. -/
theorem positive_moving_pullback_comparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z : Point) (hz : z ∈ Floer.closedStrip)
    (hRz : R / 2 + 1 ≤ z.1 + R)
    (hSz : S / 2 + 1 ≤ z.1 + S) :
    planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u S)
        (positiveEndSquare S z) =
      planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R)
        (positiveEndSquare R z) := by
  rw [positive_moving_pullback_at_endPoint T S hS z hz hSz,
    positive_moving_pullback_at_endPoint T R hR z hz hRz]

/-- The gauge pushforward reads the same taper on both positive ends. -/
theorem positive_moving_taper_comparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S) (z : Point)
    (hRz : R / 2 + 1 ≤ z.1 + R)
    (hSz : S / 2 + 1 ≤ z.1 + S) :
    taperedGaugeClock forward (positiveEndSquare S z) =
      taperedGaugeClock forward (positiveEndSquare R z) := by
  have hfour := T.preglue_at.four_le
  rw [positive_end_taperedGaugeClock forward S z (by linarith),
    positive_end_taperedGaugeClock forward R z (by linarith)]

end Positive


end Moving

end JainFirst.Unconditional.ContinuationPhysicalPhase

