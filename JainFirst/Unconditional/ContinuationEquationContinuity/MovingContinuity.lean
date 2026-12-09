module

public import JainFirst.Unconditional.ContinuationEquationContinuity.MovingCanonical
public import JainFirst.Unconditional.ContinuationEquationContinuity.Preglue
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsMovingReadout

/-!
# Continuity of the actual canonical moving frames

The exact matrix certificates imply continuity of the complete spliced
rotation fields and both alignments. The original planar-gauge pullback and
fixed midpoint assembly then imply continuity of the actual retained compact
features. Uniform first-jet convergence remains a separate geometric result;
it is not inferred from these value-continuity or uniform-bound statements.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "S₀" => Floer.closedStrip
local notation "mid" => stripTransportMidpoint

section Formula

variable {A D : Type} [TopologicalSpace A] [Fintype D]
  {a b : C(Square, D → UnitSphere)}
  {Ta : ∀ d, SphereStripTransport (stripSphereCoordinate a d)}
  {Tb : ∀ d, SphereStripTransport (stripSphereCoordinate b d)}
  {c : D → UnitSphere} {Y : A → C(Square, D → UnitSphere)} {R κ : A → ℝ}
  {RF : ∀ q, RotationField (Y q)} {La Lb : A → D → M₃}
  (certificate : ∀ q, NeckRotationFormula Ta Tb c (Y q) (R q) (κ q) (RF q) (La q) (Lb q))
  (q₀ : A) (hY : Continuous Y) (hR : Continuous R) (hκ : Continuous κ)

include certificate q₀ hY hR hκ

/-- The selected complete matrix is continuous because its certificate
identifies it with the original canonical splice formula. -/
theorem continuous_formulaRotationMatrix (d : D) : Continuous (fun q ↦ (RF q).matrix d) := by
  have h := continuous_splicedMatrix Y R κ hY hR hκ (fun q ↦ (certificate q).neck)
    (certificate q₀).fixed (fun q ↦ (certificate q).good) (idRotationFamily D) d
  exact h.congr (fun q ↦ ((certificate q).matrix_eq d).symm)

/-- The complete finite family of actual rotation matrices is continuous
in the compactified-square function space. -/
theorem continuous_formulaRotationMatrixMap : Continuous (fun q ↦ (RF q).matrixMap) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro d
  exact continuous_eval.comp
    (((continuous_formulaRotationMatrix certificate q₀ hY hR hκ d).comp continuous_fst).prodMk
      continuous_snd)

/-- Both original exterior alignments vary continuously with the neck. -/
theorem continuous_formulaRotationAlignments : Continuous La ∧ Continuous Lb := by
  constructor
  · apply continuous_pi
    intro d
    have h := continuous_splicedLeftAlign Y R κ hY hR hκ (fun q ↦ (certificate q).neck)
      (certificate q₀).fixed (fun q ↦ (certificate q).good) (idRotationFamily D) d
    exact h.congr (fun q ↦ ((certificate q).left_eq d).symm)
  · apply continuous_pi
    intro d
    have h := continuous_splicedRightAlign Y R κ hY hR hκ (fun q ↦ (certificate q).neck)
      (certificate q₀).fixed (fun q ↦ (certificate q).good) (idRotationFamily D) d
    exact h.congr (fun q ↦ ((certificate q).right_eq d).symm)

end Formula

section Moving

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => (Point × (ℝ × Base))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

attribute [local instance]
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyBaseNormedGroup
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyBaseNormedSpace
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyFeatureNormedSpace
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyFeatureDerivativeNormedSpace
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetNormedSpace
  JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetProper

variable {r : ℝ} {hr : 0 < r} {W : NativeCylindricalTestWindow hr} {forward : Bool}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))} {δ : ℝ}
  {P : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁} {C : ChordFlowCoordinates P L₀ L₁ x.val V}

private theorem continuous_movingFeatureTuple {A : Type} [TopologicalSpace A]
    (clock : C(ChordInterval, ℝ)) (p₀ : Bool ⊕ D → UnitSphere)
    (Y : A → C(Square, Target)) (Q : A → C(Square, Bool ⊕ D → M₃))
    (hY : Continuous Y) (hQ : Continuous Q) :
    Continuous (fun p : A × Square ↦
      ((clock p.2.1, (p.2.2 : ℝ)), (taperedGaugeClock forward p.2,
        ((p.2.2 : ℝ), incl (planarGaugePullbackCenter W forward (Y p.1) p.2),
          movingAssemble p₀ (Q p.1 p.2))))) := by
  have hPull := (continuous_planarGaugePullbackCenter W forward).comp hY
  have hPos : Continuous (fun p : A × Square ↦
      incl (planarGaugePullbackCenter W forward (Y p.1) p.2)) :=
    (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous.comp
      (continuous_eval.comp ((hPull.comp continuous_fst).prodMk continuous_snd))
  have hMat : Continuous (fun p : A × Square ↦ movingAssemble p₀ (Q p.1 p.2)) :=
    (contDiff_movingAssemble p₀).continuous.comp
      (continuous_eval.comp ((hQ.comp continuous_fst).prodMk continuous_snd))
  exact ((clock.continuous.comp continuous_snd.fst).prodMk
    (continuous_subtype_val.comp continuous_snd.snd)).prodMk
    (((continuous_taperedGaugeClock forward).comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_snd.snd).prodMk (hPos.prodMk hMat)))

section Negative

variable {input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)
  (hFormula : NegativeMovingFormula W forward T)

private theorem negativeMovingFeatures_apply (R : ℝ) (hR : T.start ≤ R) (q : Square) :
    (T.frames R hR).features q =
      ((T.clock q.1, (q.2 : ℝ)), (taperedGaugeClock forward q,
        ((q.2 : ℝ), incl (planarGaugePullbackCenter W forward
          (negativeBreakingPreglue C w u R) q),
          movingAssemble (sphereCoords (w.map (mid, mid))) ((T.field R hR).matrixMap q)))) := by
  have he := DFunLike.congr_fun (T.features_eq R hR) q
  have hClock := congrArg Prod.fst he
  have hTaper := congrArg (fun v ↦ v.2.1) he
  have hTime := congrArg (fun v ↦ v.2.2.1) he
  have hPosition := congrArg (fun v ↦ v.2.2.2.1) he
  apply Prod.ext
  · simpa only [compactContinuationPhysicalFeature, ContinuousMap.coe_mk] using hClock
  apply Prod.ext
  · simpa only [compactContinuationPhysicalFeature, ContinuousMap.coe_mk] using hTaper
  apply Prod.ext
  · simpa only [compactContinuationPhysicalFeature, cobordismFixedBoundaryFeature,
      ContinuousMap.coe_mk] using hTime
  apply Prod.ext
  · simpa only [compactContinuationPhysicalFeature, cobordismFixedBoundaryFeature,
      ContinuousMap.coe_mk] using hPosition
  exact T.features_frame R hR q

include hFormula

/-- Continuity of the actual retained negative rotation fields, with
all midpoint normalization and original alignments preserved. -/
theorem continuous_negativeMovingMatrixMap :
    Continuous (fun q : Ici T.start ↦ (T.field q q.property).matrixMap) := by
  have hPreg := continuous_negativeBreakingPreglue C w u T.preglue_at
  have hSphere : Continuous (fun q : Ici T.start ↦
      sphereCoordsC (negativeBreakingPreglue C w u q)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_sphereCoords.comp
      (continuous_eval.comp ((hPreg.comp continuous_fst).prodMk continuous_snd))
  exact continuous_formulaRotationMatrixMap (fun q : Ici T.start ↦ hFormula q q.property)
    ⟨T.start, le_rfl⟩ hSphere continuous_subtype_val ((continuous_subtype_val.div_const 2).neg)

/-- Continuity of both alignments of the same negative moving family. -/
theorem continuous_negativeMovingAlignments :
    Continuous (fun q : Ici T.start ↦ T.leftAlign q q.property) ∧
      Continuous (fun q : Ici T.start ↦ T.rightAlign q q.property) := by
  have hPreg := continuous_negativeBreakingPreglue C w u T.preglue_at
  have hSphere : Continuous (fun q : Ici T.start ↦
      sphereCoordsC (negativeBreakingPreglue C w u q)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_sphereCoords.comp
      (continuous_eval.comp ((hPreg.comp continuous_fst).prodMk continuous_snd))
  exact continuous_formulaRotationAlignments (fun q : Ici T.start ↦ hFormula q q.property)
    ⟨T.start, le_rfl⟩ hSphere continuous_subtype_val ((continuous_subtype_val.div_const 2).neg)

/-- Continuity of the original retained negative compact feature maps.
The physical clocks, planar pullback, position and complete frame matrix are
all those of the original construction. -/
theorem continuous_negativeMovingFeatures :
    Continuous (fun q : Ici T.start ↦ (T.frames q q.property).features) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h := continuous_movingFeatureTuple (W := W) (forward := forward) T.clock
    (sphereCoords (w.map (mid, mid)))
    (fun q : Ici T.start ↦ negativeBreakingPreglue C w u q)
    (fun q : Ici T.start ↦ (T.field q q.property).matrixMap)
    (continuous_negativeBreakingPreglue C w u T.preglue_at)
    (continuous_negativeMovingMatrixMap T hFormula)
  exact h.congr fun p ↦ (negativeMovingFeatures_apply T p.1 p.1.property p.2).symm

end Negative

section Positive

variable {output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)
  (hFormula : PositiveMovingFormula W forward T)

private theorem positiveMovingFeatures_apply (R : ℝ) (hR : T.start ≤ R) (q : Square) :
    (T.frames R hR).features q =
      ((T.clock q.1, (q.2 : ℝ)), (taperedGaugeClock forward q,
        ((q.2 : ℝ), incl (planarGaugePullbackCenter W forward
          (positiveBreakingPreglue C w u R) q),
          movingAssemble (sphereCoords (w.map (mid, mid))) ((T.field R hR).matrixMap q)))) := by
  have he := DFunLike.congr_fun (T.features_eq R hR) q
  have hClock := congrArg Prod.fst he
  have hTaper := congrArg (fun v ↦ v.2.1) he
  have hTime := congrArg (fun v ↦ v.2.2.1) he
  have hPosition := congrArg (fun v ↦ v.2.2.2.1) he
  apply Prod.ext
  · simpa only [compactContinuationPhysicalFeature, ContinuousMap.coe_mk] using hClock
  apply Prod.ext
  · simpa only [compactContinuationPhysicalFeature, ContinuousMap.coe_mk] using hTaper
  apply Prod.ext
  · simpa only [compactContinuationPhysicalFeature, cobordismFixedBoundaryFeature,
      ContinuousMap.coe_mk] using hTime
  apply Prod.ext
  · simpa only [compactContinuationPhysicalFeature, cobordismFixedBoundaryFeature,
      ContinuousMap.coe_mk] using hPosition
  exact T.features_frame R hR q

include hFormula

/-- Continuity of the actual retained positive rotation fields, with
all midpoint normalization and original alignments preserved. -/
theorem continuous_positiveMovingMatrixMap :
    Continuous (fun q : Ici T.start ↦ (T.field q q.property).matrixMap) := by
  have hPreg := continuous_positiveBreakingPreglue C w u T.preglue_at
  have hSphere : Continuous (fun q : Ici T.start ↦
      sphereCoordsC (positiveBreakingPreglue C w u q)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_sphereCoords.comp
      (continuous_eval.comp ((hPreg.comp continuous_fst).prodMk continuous_snd))
  exact continuous_formulaRotationMatrixMap (fun q : Ici T.start ↦ hFormula q q.property)
    ⟨T.start, le_rfl⟩ hSphere continuous_subtype_val (continuous_subtype_val.div_const 2)

/-- Continuity of both alignments of the same positive moving family. -/
theorem continuous_positiveMovingAlignments :
    Continuous (fun q : Ici T.start ↦ T.leftAlign q q.property) ∧
      Continuous (fun q : Ici T.start ↦ T.rightAlign q q.property) := by
  have hPreg := continuous_positiveBreakingPreglue C w u T.preglue_at
  have hSphere : Continuous (fun q : Ici T.start ↦
      sphereCoordsC (positiveBreakingPreglue C w u q)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_sphereCoords.comp
      (continuous_eval.comp ((hPreg.comp continuous_fst).prodMk continuous_snd))
  exact continuous_formulaRotationAlignments (fun q : Ici T.start ↦ hFormula q q.property)
    ⟨T.start, le_rfl⟩ hSphere continuous_subtype_val (continuous_subtype_val.div_const 2)

/-- Continuity of the original retained positive compact feature maps.
The physical clocks, planar pullback, position and complete frame matrix are
all those of the original construction. -/
theorem continuous_positiveMovingFeatures :
    Continuous (fun q : Ici T.start ↦ (T.frames q q.property).features) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h := continuous_movingFeatureTuple (W := W) (forward := forward) T.clock
    (sphereCoords (w.map (mid, mid)))
    (fun q : Ici T.start ↦ positiveBreakingPreglue C w u q)
    (fun q : Ici T.start ↦ (T.field q q.property).matrixMap)
    (continuous_positiveBreakingPreglue C w u T.preglue_at)
    (continuous_positiveMovingMatrixMap T hFormula)
  exact h.congr fun p ↦ (positiveMovingFeatures_apply T p.1 p.1.property p.2).symm

end Positive

end Moving

end JainFirst.Unconditional.ContinuationEquationContinuity
