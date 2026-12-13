module

public import JainFirst.Unconditional.CompactCompositionFrames.Selected

/-! Choose the frames once on every matched pair. On a finite retained carrier, take a common positive radius and one first derivative bound for all three comparisons. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactBoundsFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters
local notation "Times" => Set.prod (Icc (-6 : ℝ) 6) (Icc (0 : ℝ) 1)

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => (((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactBoundsDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactBoundsDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactBoundsJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)


variable {R : RoundTrip E} {δ : ℝ} {p : R.Matched}

namespace Family

def bound (W : Family p δ) : ℝ :=
  max W.mapBound (max W.frameBound (max W.coefficients.frameNormBound W.coefficients.jetBound))

theorem common_at (W : Family p δ) {r B : ℝ} (hr : r ≤ W.coefficients.radius)
    (hb : W.bound ≤ B) (T : ℝ) (hT : W.start ≤ T) :
    r ≤ (W.equation T hT).tube.radius ∧
    (∀ q, ‖(W.atLength T hT).frame.matrix q‖ ≤ B) ∧
    ∀ z ∈ S₀,
      ‖fderivWithin ℝ (J ∘ stripMap (p.preglue T)) S₀ z‖ ≤ B ∧
      ‖fderivWithin ℝ (stripMap (W.atLength T hT).frame.matrix) S₀ z‖ ≤ B ∧
      ‖fderivWithin ℝ (stripMap (W.equation T hT).features) S₀ z‖ ≤ B := by
  obtain ⟨hm,hf,hn,hj⟩ : W.mapBound ≤ B ∧ W.frameBound ≤ B ∧
      W.coefficients.frameNormBound ≤ B ∧ W.coefficients.jetBound ≤ B := by
    simpa only [bound,max_le_iff] using hb
  refine ⟨by rw [W.radius]; exact hr, fun q ↦ ?_,fun z hz ↦
    ⟨((W.atLength T hT).map_bound z hz).trans hm,
      ((W.atLength T hT).frame_bound z hz).trans hf,(W.jet T hT z hz).trans hj⟩⟩
  have hh := W.coefficients.featureSet_frameNorm _ ((W.atLength T hT).sectionAt.features_mem q)
  rw [W.frameFeature_eq,(W.atLength T hT).features_eq] at hh
  exact hh.trans hn

end Family

/-- All three ordered comparisons, on the full matched carrier. -/
abbrev Selected (R : Fin 3 → RoundTrip E) (δ : ℝ) :=
  ∀ j, ∀ b : (R j).Matched, Family b δ

theorem selected_exists (R : Fin 3 → RoundTrip E)
    (hbase : ∀ j, NondegenerateEnd (R j).base (R j).lower (R j).upper)
    (hδ : 0 ≤ δ) : Nonempty (Selected R δ) :=
  ⟨fun j b ↦ Classical.choice (nonempty_family b (hbase j) hδ)⟩

namespace Selected

variable {Q : Fin 3 → RoundTrip E} (W : Selected Q δ)
  {P : Fin 3 → Type*} [∀ j, Finite (P j)] (a : ∀ j, P j → (Q j).Matched)

/-- Each bound pertains to the same retained equation, including on an empty family. -/
theorem common :
    ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ S ≥ (4 : ℝ), ∀ j b,
      r ≤ (W j (a j b)).coefficients.radius ∧ (W j (a j b)).bound ≤ B ∧
      (W j (a j b)).start ≤ S := by
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j b, r ≤ (W j (a j b)).coefficients.radius :=
    eventually_all.mpr fun j ↦ eventually_all.mpr fun b ↦
      (eventually_le_nhds (W j (a j b)).coefficients.radius_pos).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ B in atTop, ∀ j b, (W j (a j b)).bound ≤ B :=
    eventually_all.mpr fun j ↦ eventually_all.mpr fun _ ↦ eventually_ge_atTop _
  have hs : ∀ᶠ S in atTop, ∀ j b, (W j (a j b)).start ≤ S :=
    eventually_all.mpr fun j ↦ eventually_all.mpr fun _ ↦ eventually_ge_atTop _
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hp,hR⟩ := (hp.and hr).exists
  obtain ⟨B,hB,hB'⟩ := ((eventually_ge_atTop (0 : ℝ)).and hb).exists
  obtain ⟨S,hS,hS'⟩ := ((eventually_ge_atTop (4 : ℝ)).and hs).exists
  exact ⟨r,hp,B,hB,S,hS,fun j b ↦ ⟨hR j b,hB' j b,hS' j b⟩⟩

theorem uniform_small (hδ : 0 ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ j b, ∀ h : (W j (a j b)).start ≤ T,
      ‖((W j (a j b)).equation T h).sectionMap 0‖ < ε :=
  eventually_all.mpr fun j ↦ eventually_all.mpr fun b ↦ (W j (a j b)).small hδ hε

theorem rigid_bounds (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    [∀ j, Finite (Q j).Outer] [∀ j, Finite (Q j).Middle]
    [∀ j x o, Finite ((Q j).RigidLeft Z δ x o)]
    [∀ j i x, Finite ((Q j).RigidRight Z δ i x)] :
    ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ S ≥ (4 : ℝ), ∀ j, ∀ b : (Q j).RigidPairs Z δ,
      let w := W j ((Q j).matchedPair Z δ b)
      r ≤ w.coefficients.radius ∧ w.bound ≤ B ∧ w.start ≤ S := by
  let _ : ∀ j, Finite ((Q j).RigidPairs Z δ) := fun j ↦ (Q j).finite_rigidPairs Z δ
  exact W.common (P := fun j ↦ (Q j).RigidPairs Z δ) (fun j ↦ (Q j).matchedPair Z δ)

end Selected

end JainFirst.Unconditional.CompactCompositionFrames
