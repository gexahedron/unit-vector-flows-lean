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

local instance movingContinuityJetProper : ProperSpace (Feature × (Point →L[ℝ] Feature)) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Feature × (Point →L[ℝ] Feature))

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

section Negative

variable {input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)
  (hFormula : NegativeMovingFormula W forward T)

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
  have hPreg := continuous_negativeBreakingPreglue C w u T.preglue_at
  have hPull := (continuous_planarGaugePullbackCenter W forward).comp hPreg
  have hPos : Continuous (fun p : Ici T.start × Square ↦
      incl (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u p.1) p.2)) :=
    (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous.comp
      (continuous_eval.comp ((hPull.comp continuous_fst).prodMk continuous_snd))
  have hMat : Continuous (fun p : Ici T.start × Square ↦
      movingAssemble (sphereCoords (w.map (mid, mid))) ((T.field p.1 p.1.property).matrixMap p.2)) :=
    (contDiff_movingAssemble (sphereCoords (w.map (mid, mid)))).continuous.comp
      (continuous_eval.comp
        (((continuous_negativeMovingMatrixMap T hFormula).comp continuous_fst).prodMk continuous_snd))
  have hFeature : Continuous (fun p : Ici T.start × Square ↦
      ((T.clock p.2.1, (p.2.2 : ℝ)), (taperedGaugeClock forward p.2,
        ((p.2.2 : ℝ), incl (planarGaugePullbackCenter W forward
          (negativeBreakingPreglue C w u p.1) p.2),
          movingAssemble (sphereCoords (w.map (mid, mid)))
            ((T.field p.1 p.1.property).matrixMap p.2))))) :=
    ((T.clock.continuous.comp continuous_snd.fst).prodMk
      (continuous_subtype_val.comp continuous_snd.snd)).prodMk
      (((continuous_taperedGaugeClock forward).comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_snd.snd).prodMk (hPos.prodMk hMat)))
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply hFeature.congr
  intro p
  have hm := T.features_frame p.1 p.1.property p.2
  rw [T.features_eq p.1 p.1.property] at hm ⊢
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hm.symm)))

end Negative

section Positive

variable {output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)
  (hFormula : PositiveMovingFormula W forward T)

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
  have hPreg := continuous_positiveBreakingPreglue C w u T.preglue_at
  have hPull := (continuous_planarGaugePullbackCenter W forward).comp hPreg
  have hPos : Continuous (fun p : Ici T.start × Square ↦
      incl (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u p.1) p.2)) :=
    (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous.comp
      (continuous_eval.comp ((hPull.comp continuous_fst).prodMk continuous_snd))
  have hMat : Continuous (fun p : Ici T.start × Square ↦
      movingAssemble (sphereCoords (w.map (mid, mid))) ((T.field p.1 p.1.property).matrixMap p.2)) :=
    (contDiff_movingAssemble (sphereCoords (w.map (mid, mid)))).continuous.comp
      (continuous_eval.comp
        (((continuous_positiveMovingMatrixMap T hFormula).comp continuous_fst).prodMk continuous_snd))
  have hFeature : Continuous (fun p : Ici T.start × Square ↦
      ((T.clock p.2.1, (p.2.2 : ℝ)), (taperedGaugeClock forward p.2,
        ((p.2.2 : ℝ), incl (planarGaugePullbackCenter W forward
          (positiveBreakingPreglue C w u p.1) p.2),
          movingAssemble (sphereCoords (w.map (mid, mid)))
            ((T.field p.1 p.1.property).matrixMap p.2))))) :=
    ((T.clock.continuous.comp continuous_snd.fst).prodMk
      (continuous_subtype_val.comp continuous_snd.snd)).prodMk
      (((continuous_taperedGaugeClock forward).comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_snd.snd).prodMk (hPos.prodMk hMat)))
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply hFeature.congr
  intro p
  have hm := T.features_frame p.1 p.1.property p.2
  rw [T.features_eq p.1 p.1.property] at hm ⊢
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hm.symm)))

end Positive

end Moving

end JainFirst.Unconditional.ContinuationEquationContinuity
