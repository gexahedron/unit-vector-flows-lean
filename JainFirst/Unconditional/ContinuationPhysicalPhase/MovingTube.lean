module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment

/-!
# Whole-radius comparison of the actual moving continuation tubes

The original moving readout first applies its retained base readout in the
planar-gauge pullback and then the original forward shear. On either
exterior component window, both necks have the same taper and the same
pulled-back centre. The actual O3 comparison identifies their full
physical displacement. Whole-fibre naturality of the retained base
readout therefore identifies the actual tubes on their entire original
common ball, for both values of the original direction Bool.

The naturality premise is exactly a law of the given base readout; it
does not replace that readout or select another family.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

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
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (Plane × Plane)) × (D → Plane))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb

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

local notation "Sq" => (ChordInterval × ChordInterval)

-- Read the clock and the centre before specializing to either preglue.
private theorem physical_parts
    {c : C(ChordInterval, ℝ)} {center : C(Sq, Target)}
    {A : C(Sq, Fibre →L[ℝ] Amb)} {f : C(Sq, Point × (ℝ × Base))}
    (h : f = compactContinuationPhysicalFeature forward c
      (cobordismFixedBoundaryFeature (cobordismFixedBoundary_fullAmbientInclusion D) center A))
    (q : Sq) :
    (f q).2.1 = taperedGaugeClock forward q ∧
    (f q).2.2.1 = q.2.val ∧
    (f q).2.2.2.1 = cobordismFixedBoundary_fullAmbientInclusion D (center q) := by
  subst f
  exact ⟨rfl, rfl, rfl⟩

section Negative

variable {input : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- One constant anchor isometry identifies the original negative
moving tubes on their entire original common ball. -/
theorem negative_moving_end_tube_comparison
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : z₀.1 - R ≤ -(R / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1)
    (hRz : z.1 - R ≤ -(R / 2) - 1)
    (hSz : z.1 - S ≤ -(S / 2) - 1) (v : Fibre)
    (hv : v ∈ ball 0 (T.frames R hR).tube.radius) :
    (T.frames S hS).tube.tube
        (negativeEndPoint S z, negativeMovingEndComparison T R S hR hS z₀ v) =
      (T.frames R hR).tube.tube (negativeEndPoint R z, v) := by
  let e := negativeMovingEndComparison T R S hR hS z₀
  have hvA : v ∈ ball 0 T.coefficients.radius := by
    simpa only [(T.frames R hR).tube_radius] using hv
  have hev : e v ∈ ball 0 T.coefficients.radius := by
    simpa only [mem_ball, dist_zero_right, e.norm_map] using hvA
  apply (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isEmbedding.injective
  rw [← (T.frames S hS).readout_tube (negativeEndPoint S z)
      (negativeEndPoint_closed S hz) (e v) hev,
    ← (T.frames R hR).readout_tube (negativeEndPoint R z)
      (negativeEndPoint_closed R hz) v hvA]
  simp only [T.readout_eq, continuationPhysicalReadout]
  have a := physical_parts (T.features_eq S hS) (negativeEndSquare S z)
  have b := physical_parts (T.features_eq R hR) (negativeEndSquare R z)
  apply congrArg₂ (planarGaugeAmbientMotion W)
  · exact a.1.trans ((negative_moving_taper_comparison T R S hR hS z hRz hSz).trans b.1.symm)
  · apply hNatural
    · exact a.2.1.trans b.2.1.symm
    · exact a.2.2.trans ((congrArg (cobordismFixedBoundary_fullAmbientInclusion D)
        (negative_moving_pullback_comparison T R S hR hS z hz hRz hSz)).trans b.2.2.symm)
    · exact negative_moving_end_ambient_comparison T R S hR hS z₀ z
        hz₀ hz hR₀ hS₀ hRz hSz v

end Negative

section Positive

variable {output : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- One constant anchor isometry identifies the original positive
moving tubes on their entire original common ball. -/
theorem positive_moving_end_tube_comparison
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : R / 2 + 1 ≤ z₀.1 + R)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S)
    (hRz : R / 2 + 1 ≤ z.1 + R)
    (hSz : S / 2 + 1 ≤ z.1 + S) (v : Fibre)
    (hv : v ∈ ball 0 (T.frames R hR).tube.radius) :
    (T.frames S hS).tube.tube
        (positiveEndPoint S z, positiveMovingEndComparison T R S hR hS z₀ v) =
      (T.frames R hR).tube.tube (positiveEndPoint R z, v) := by
  let e := positiveMovingEndComparison T R S hR hS z₀
  have hvA : v ∈ ball 0 T.coefficients.radius := by
    simpa only [(T.frames R hR).tube_radius] using hv
  have hev : e v ∈ ball 0 T.coefficients.radius := by
    simpa only [mem_ball, dist_zero_right, e.norm_map] using hvA
  apply (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isEmbedding.injective
  rw [← (T.frames S hS).readout_tube (positiveEndPoint S z)
      (positiveEndPoint_closed S hz) (e v) hev,
    ← (T.frames R hR).readout_tube (positiveEndPoint R z)
      (positiveEndPoint_closed R hz) v hvA]
  simp only [T.readout_eq, continuationPhysicalReadout]
  have a := physical_parts (T.features_eq S hS) (positiveEndSquare S z)
  have b := physical_parts (T.features_eq R hR) (positiveEndSquare R z)
  apply congrArg₂ (planarGaugeAmbientMotion W)
  · exact a.1.trans ((positive_moving_taper_comparison T R S hR hS z hRz hSz).trans b.1.symm)
  · apply hNatural
    · exact a.2.1.trans b.2.1.symm
    · exact a.2.2.trans ((congrArg (cobordismFixedBoundary_fullAmbientInclusion D)
        (positive_moving_pullback_comparison T R S hR hS z hz hRz hSz)).trans b.2.2.symm)
    · exact positive_moving_end_ambient_comparison T R S hR hS z₀ z
        hz₀ hz hR₀ hS₀ hRz hSz v

end Positive

end JainFirst.Unconditional.ContinuationPhysicalPhase

