module

public import JainFirst.Pairwise.NativeRetainedCompactBoundaryGramTransport
public import JainFirst.NativeInterface.V2.BraneSupportTangent
public import JainFirst.Pairwise.NativeRetainedCompactHalfStripRecoveryTrace
public import JainFirst.Pairwise.NativeRetainedCompactRecoveryReadback
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.StripDomain
import all JainFirst.NativeInterface.V2.Data

/-!
# Original compact Gram trace transport through valid collar supports

The current brane records remain unchanged globally. At each required collar
point their actual supports agree with the original endpoint supports, and
their genuine smooth embeddings identify the same intrinsic tangent. The
pointwise Gram maps therefore carry both original planes at the recovered
nonzero state. The two signed suppliers retain one initial recovery and all
its original certificates, closed-half-strip smoothness and exact readback.

Smooth embeddedness on the required collar is explicit geometric input.
It is supplied by the actual embedding factories, not by the weak
FramedSectionAt record alone. No globally constant brane record, target
trace law, operator estimate, radius change or weighted translation isometry
is assumed. The separate cylindrical moving target is not identified with
this sphere-product target.

Uncompiled source candidate. Completed cutoff maps remain a later step.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000

local instance retainedSupportGramTraceExponent : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "Fibre" => D → R²
local notation "Ambient" => D → Vec3
local notation "Features" => CobordismFixedBoundaryFeatures (D → R²) (D → Vec3)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K₀ : ContinuationData form}
  {input₀ output₀ : C(ChordInterval, D → UnitSphere)}
  {v : ContinuationStrip K₀ (fun _ ↦ range j₀) (fun _ ↦ range j₁) input₀ output₀}
  {δ Rcut : ℝ} {C : FixedSphereProductReadout j₀ j₁ v δ Rcut}


section Pointwise

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {input output : C(ChordInterval, D → UnitSphere)}

/-- Both actual Gram maps preserve the original trace planes using the
same physical point and the actual embedded support at this collar point.
No equality of full brane records is required. -/
theorem retainedCompactGramChange_boundary_mapsTo_of_embedded_support
    (g : FixedSphereProductReadoutGeometry C)
    (Acoeff : FixedCoefficients incl F) {centre : C(Square, Target)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output Acoeff centre)
    (side : Bool) (s shift : ℝ) (ξ : Point → Fibre)
    (hPlane : ξ (s, if side then 1 else 0) ∈ C.planes side (s + shift))
    (hx : ξ (s, if side then 1 else 0) ∈ ball (0 : Fibre) C.tube.radius)
    (hPoint : C.tube.tube (((s, if side then 1 else 0) : Point) + (shift, 0),
      ξ (s, if side then 1 else 0)) = stripMap (W.tube.map 0) (s, if side then 1 else 0))
    (hSmooth : IsSmoothEmbedding
      (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)).model
      (sphereProductModel D) ∞
      (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)).embedding)
    (hSupport :
      (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)).support =
        (if side then range j₁ else range j₀)) :
    let z : Point := (s, if side then 1 else 0)
    let zero : Point → Fibre := fun _ ↦ 0
    let M := retainedCompactGramChange W.tube C.tube 0 shift zero ξ
    let N := retainedCompactGramChange C.tube W.tube shift 0 ξ zero
    MapsTo (M z) (C.planes side (s + shift)) (W.planes side s) ∧
      MapsTo (N z) (W.planes side s) (C.planes side (s + shift)) := by
  let z : Point := (s, if side then 1 else 0)
  let zero : Point → Fibre := fun _ ↦ 0
  let M := retainedCompactGramChange W.tube C.tube 0 shift zero ξ
  let N := retainedCompactGramChange C.tube W.tube shift 0 ξ zero
  have hz : z ∈ Floer.closedStrip := by
    cases side
    · change (0 : ℝ) ∈ Icc (0 : ℝ) 1
      exact ⟨le_rfl, zero_le_one⟩
    · change (1 : ℝ) ∈ Icc (0 : ℝ) 1
      exact ⟨zero_le_one, le_rfl⟩
  have hzShift : z + (shift, 0) = (s + shift, if side then 1 else 0) := by
    ext
    · rfl
    · exact add_zero _
  have h0 : (0 : Fibre) ∈ ball 0 W.tube.radius := mem_ball_self W.tube.radius_pos
  have hWpoint : stripMap (W.tube.map 0) z = W.tube.tube (z, 0) := by
    rw [W.tube.stripMap_eq_tube W.tube.zero_mem_region hz]
    simp only [map_zero]
  have hSame : W.tube.tube (z + ((0, 0) : Point), zero z) =
      C.tube.tube (z + (shift, 0), ξ z) := by
    simpa only [Prod.mk_zero_zero, add_zero] using hWpoint.symm.trans hPoint.symm
  let F₀ : Fibre ≃L[ℝ] Fibre := W.tube.tube_frame z 0 h0
  let F₁ : Fibre ≃L[ℝ] Fibre :=
    C.tube.tube_frame (s + shift, if side then 1 else 0) (ξ z) hx
  have hM (a : Fibre) : M z a = F₀ (F₁.symm a) := by
    simpa only [Prod.mk_zero_zero, add_zero, hzShift] using
      retainedCompactGramChange_apply_eq_native_closed W.tube C.tube 0 shift zero ξ hz h0 hx hSame a
  have hN (a : Fibre) : N z a = F₁ (F₀.symm a) := by
    simpa only [Prod.mk_zero_zero, add_zero, hzShift] using
      retainedCompactGramChange_apply_eq_native_closed C.tube W.tube shift 0 ξ zero hz hx h0 hSame.symm a
  have hC := retainedCompact_tubeFrame_mem_iff_originalTangent
    g side (s + shift) (ξ z) hPlane hx
  have hW (a : Fibre) :
      F₀ a ∈ W.planes side s ↔
        (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)).TangentAt
          (stripMap (W.tube.map 0) z) a := by
    have hFrame : (W.tube.frame 0 z : Fibre ≃L[ℝ] Fibre) = F₀ := by
      simpa only [F₀, map_zero] using
        (W.tube.frame_eq_tubeFrame (b := 0) W.tube.zero_mem_region hz)
    cases side
    · have h := W.lower_tangent 0 W.tube.zero_mem_core s a
      rw [hFrame] at h
      exact h
    · have h := W.upper_tangent 0 W.tube.zero_mem_core s a
      rw [hFrame] at h
      exact h
  have hTangents (a : Fibre) :
      (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)).TangentAt
          (stripMap (W.tube.map 0) z) a ↔
        (if side then cobordismFixedBoundary_embeddingBrane j₁
          else cobordismFixedBoundary_embeddingBrane j₀).TangentAt
          (stripMap (W.tube.map 0) z) a := by
    cases side
    · exact BraneData.tangentAt_iff_of_support_eq
        (lowerBrane (stripParameter s)) (cobordismFixedBoundary_embeddingBrane j₀)
        hSmooth j₀.isSmoothEmbedding hSupport _ a
    · exact BraneData.tangentAt_iff_of_support_eq
        (upperBrane (stripParameter s)) (cobordismFixedBoundary_embeddingBrane j₁)
        hSmooth j₁.isSmoothEmbedding hSupport _ a
  have hWOriginal (a : Fibre) := (hW a).trans (hTangents a)
  have hPointC : C.tube.tube ((s + shift, if side then 1 else 0), ξ z) =
      stripMap (W.tube.map 0) z := by
    simpa only [hzShift] using hPoint
  rw [← hPointC] at hWOriginal
  constructor
  · intro a ha
    rw [hM]
    apply (hWOriginal (F₁.symm a)).2
    apply (hC (F₁.symm a)).1
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using ha
  · intro a ha
    rw [hN]
    apply (hC (F₀.symm a)).2
    apply (hWOriginal (F₀.symm a)).1
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using ha


end Pointwise

section Breakings

variable {A : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {middle outer : HamiltonianChord A L₀ L₁}
  {coordinates : ChordFlowCoordinates A L₀ L₁ middle.val V}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}

/-- The negative original compact endpoint: keep the same initially chosen
Q and all its certificates, and derive both original Gram trace maps on
the complete closed negative quarter half-strip. -/
theorem exists_negative_retainedCompact_halfStripRecoveryGramTrace
    {input : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper input middle.val} {u : Strip A middle outer}
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u)
    (g : FixedSphereProductReadoutGeometry C) (hPhysical : v.map = u.map)
    (hLower : range j₀ = L₀) (hUpper : range j₁ = L₁)
    (hRate : EndpointRateSupplier A L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper A L₀ L₁)
    (hLowerSmooth : ∀ s : ℝ, s ≤ 0 → IsSmoothEmbedding
      (lowerBrane (stripParameter s)).model (sphereProductModel D) ∞
      (lowerBrane (stripParameter s)).embedding)
    (hUpperSmooth : ∀ s : ℝ, s ≤ 0 → IsSmoothEmbedding
      (upperBrane (stripParameter s)).model (sphereProductModel D) ∞
      (upperBrane (stripParameter s)).embedding) :
    ∃ (U : Set Features) (Q : Features × Ambient → Fibre) (ρ ε B : ℝ),
      IsOpen U ∧
      range (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix) ⊆ U ∧
      0 < ρ ∧ ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ) ∧
      (∀ q : Square,
        Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q, 0) = 0) ∧
      (∀ (q : Square) (y : Target),
        incl y - incl (v.map q) ∈ ball (0 : Ambient) ρ →
          let x := Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q,
            incl y - incl (v.map q))
          x ∈ ball (0 : Fibre) (min g.physicalCompactTube.radius C.tube.radius) ∧
            g.physicalCompactTube.tube (q, x) = y) ∧
      0 < ε ∧ ε ≤ ρ / 2 ∧ 0 < B ∧
      (∀ (shift : ℝ) (e : Point → Ambient) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
        let ξ := retainedCompactRecoveryCoordinates g Q shift e
        ContDiffAt ℝ ∞ ξ z ∧
          (‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * (‖e z‖ + ‖fderiv ℝ e z‖)) ∧
          ∀ y : Target, e z = incl y - incl (stripMap v.map (z + (shift, 0))) →
            ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
              C.tube.tube (z + (shift, 0), ξ z) = y) ∧
      (∀ (side : Bool) (s : ℝ) (y : Target),
        y ∈ (if side then range j₁ else range j₀) →
        let q : Square := (stripParameter s, if side then chordFinish else chordStart)
        ‖incl y - incl (v.map q)‖ < ε →
        Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q,
          incl y - incl (v.map q)) ∈ C.planes side s) ∧
      ∃ rate > (0 : ℝ), δ < rate ∧ ∃ Bambient > (0 : ℝ),
        ∀ᶠ R in atTop, ∀ hR : T.start ≤ R,
          (∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 4) →
            ‖negativeOrdinaryAmbientDifference coordinates w u incl R z‖ ≤
              Bambient * Real.exp (-(rate * (R / 4)))) ∧
          (∀ z ∈ Floer.openStrip, z.1 ≤ -(R / 4) →
            ‖negativeOrdinaryAmbientDifference coordinates w u incl R z‖ +
              ‖fderiv ℝ (negativeOrdinaryAmbientDifference coordinates w u incl R) z‖ ≤
                Bambient * Real.exp (-(rate * (R / 4)))) ∧
          ContDiffOn ℝ ∞
            (retainedCompactRecoveryCoordinates g Q R
              (negativeOrdinaryAmbientDifference coordinates w u incl R))
            (Floer.closedStrip ∩ {z : Point | z.1 ≤ -(R / 4)}) ∧
          (∀ (side : Bool) (s : ℝ), s ≤ -(R / 4) →
            retainedCompactRecoveryCoordinates g Q R
              (negativeOrdinaryAmbientDifference coordinates w u incl R)
              (s, if side then 1 else 0) ∈ C.planes side (s + R)) ∧
          (∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 4) →
            let ξ := retainedCompactRecoveryCoordinates g Q R
              (negativeOrdinaryAmbientDifference coordinates w u incl R)
            ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
              C.tube.tube (z + (R, 0), ξ z) =
                stripMap ((T.frames R hR).tube.map 0) z) ∧
          (∀ (side : Bool) (s : ℝ), s ≤ -(R / 4) →
            let z : Point := (s, if side then 1 else 0)
            let ξ := retainedCompactRecoveryCoordinates g Q R
              (negativeOrdinaryAmbientDifference coordinates w u incl R)
            let zero : Point → Fibre := fun _ ↦ 0
            let M := retainedCompactGramChange (T.frames R hR).tube C.tube 0 R zero ξ
            let N := retainedCompactGramChange C.tube (T.frames R hR).tube R 0 ξ zero
            MapsTo (M z) (C.planes side (s + R)) ((T.frames R hR).planes side s) ∧
              MapsTo (N z) ((T.frames R hR).planes side s) (C.planes side (s + R))) := by
  obtain ⟨U, Q, ρ, ε, B, hU, hKU, hρ, hQ, hZero, hRecover,
      hε, hερ, hB, hRegional, hTrace, rate, hrate, hgap, Bambient, hBambient, hAfter⟩ :=
    exists_negative_retainedCompact_halfStripRecoveryTrace
      T g hPhysical hLower hUpper hRate hcol
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  refine ⟨U, Q, ρ, ε, B, hU, hKU, hρ, hQ, hZero, hRecover,
    hε, hερ, hB, hRegional, hTrace, rate, hrate, hgap, Bambient, hBambient, ?_⟩
  filter_upwards [hAfter, hexp.eventually (Iio_mem_nhds hρ)] with R hAfterR hSmall
  intro hR
  obtain ⟨hValue, hJet, hSmooth, hPlane⟩ := hAfterR hR
  let e := negativeOrdinaryAmbientDifference coordinates w u incl R
  let ξ := retainedCompactRecoveryCoordinates g Q R e
  have hPhysicalDifference (z : Point) :
      e z = incl (stripMap ((T.frames R hR).tube.map 0) z) -
        incl (stripMap v.map (z + (R, 0))) := by
    change incl (stripMap (negativeBreakingPreglue coordinates w u R) z) -
      incl (stripMap u.map (z + (R, 0))) = _
    rw [(T.frames R hR).centre_map, hPhysical]
  have hRead (z : Point) (hz : z ∈ Floer.closedStrip) (hs : z.1 ≤ -(R / 4)) :
      ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
        C.tube.tube (z + (R, 0), ξ z) =
          stripMap ((T.frames R hR).tube.map 0) z :=
    retainedCompactRecoveryCoordinates_nativeReadback g Q ρ hRecover R e z
      (stripMap ((T.frames R hR).tube.map 0) z) (hPhysicalDifference z)
      ((hValue z hz hs).trans_lt hSmall)
  refine ⟨hValue, hJet, hSmooth, hPlane, hRead, ?_⟩
  intro side s hs
  have hz : ((s, if side then 1 else 0) : Point) ∈ Floer.closedStrip := by
    cases side <;> simp [Floer.closedStrip]
  have hRec := hRead (s, if side then 1 else 0) hz hs
  have hFour : (4 : ℝ) ≤ R := T.preglue_at.four_le.trans hR
  have hsCollar : s ≤ 0 := by linarith
  have hc : NegativeCollarPoint (stripParameter s) := Or.inr ⟨s, hsCollar, rfl⟩
  have hEmbedded : IsSmoothEmbedding
      (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)).model
      (sphereProductModel D) ∞
      (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)).embedding := by
    cases side
    · exact hLowerSmooth s hsCollar
    · exact hUpperSmooth s hsCollar
  have hSupport :
      (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)).support =
        (if side then range j₁ else range j₀) := by
    cases side
    · exact ((T.frames R hR).lower_support _).trans
        ((hcol.lower_eq _ hc).trans hLower.symm)
    · exact ((T.frames R hR).upper_support _).trans
        ((hcol.upper_eq _ hc).trans hUpper.symm)
  exact retainedCompactGramChange_boundary_mapsTo_of_embedded_support g T.coefficients
    (T.frames R hR) side s R ξ (hPlane side s hs) hRec.1 hRec.2 hEmbedded hSupport

/-- The positive original compact endpoint: keep the same initially chosen
Q and all its certificates, and derive both original Gram trace maps on
the complete closed positive quarter half-strip. -/
theorem exists_positive_retainedCompact_halfStripRecoveryGramTrace
    {output : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper middle.val output} {u : Strip A outer middle}
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u)
    (g : FixedSphereProductReadoutGeometry C) (hPhysical : v.map = u.map)
    (hLower : range j₀ = L₀) (hUpper : range j₁ = L₁)
    (hRate : EndpointRateSupplier A L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper A L₀ L₁)
    (hLowerSmooth : ∀ s : ℝ, 1 ≤ s → IsSmoothEmbedding
      (lowerBrane (stripParameter s)).model (sphereProductModel D) ∞
      (lowerBrane (stripParameter s)).embedding)
    (hUpperSmooth : ∀ s : ℝ, 1 ≤ s → IsSmoothEmbedding
      (upperBrane (stripParameter s)).model (sphereProductModel D) ∞
      (upperBrane (stripParameter s)).embedding) :
    ∃ (U : Set Features) (Q : Features × Ambient → Fibre) (ρ ε B : ℝ),
      IsOpen U ∧
      range (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix) ⊆ U ∧
      0 < ρ ∧ ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ) ∧
      (∀ q : Square,
        Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q, 0) = 0) ∧
      (∀ (q : Square) (y : Target),
        incl y - incl (v.map q) ∈ ball (0 : Ambient) ρ →
          let x := Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q,
            incl y - incl (v.map q))
          x ∈ ball (0 : Fibre) (min g.physicalCompactTube.radius C.tube.radius) ∧
            g.physicalCompactTube.tube (q, x) = y) ∧
      0 < ε ∧ ε ≤ ρ / 2 ∧ 0 < B ∧
      (∀ (shift : ℝ) (e : Point → Ambient) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
        let ξ := retainedCompactRecoveryCoordinates g Q shift e
        ContDiffAt ℝ ∞ ξ z ∧
          (‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * (‖e z‖ + ‖fderiv ℝ e z‖)) ∧
          ∀ y : Target, e z = incl y - incl (stripMap v.map (z + (shift, 0))) →
            ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
              C.tube.tube (z + (shift, 0), ξ z) = y) ∧
      (∀ (side : Bool) (s : ℝ) (y : Target),
        y ∈ (if side then range j₁ else range j₀) →
        let q : Square := (stripParameter s, if side then chordFinish else chordStart)
        ‖incl y - incl (v.map q)‖ < ε →
        Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q,
          incl y - incl (v.map q)) ∈ C.planes side s) ∧
      ∃ rate > (0 : ℝ), δ < rate ∧ ∃ Bambient > (0 : ℝ),
        ∀ᶠ R in atTop, ∀ hR : T.start ≤ R,
          (∀ z ∈ Floer.closedStrip, R / 4 ≤ z.1 →
            ‖positiveOrdinaryAmbientDifference coordinates w u incl R z‖ ≤
              Bambient * Real.exp (-(rate * (R / 4)))) ∧
          (∀ z ∈ Floer.openStrip, R / 4 ≤ z.1 →
            ‖positiveOrdinaryAmbientDifference coordinates w u incl R z‖ +
              ‖fderiv ℝ (positiveOrdinaryAmbientDifference coordinates w u incl R) z‖ ≤
                Bambient * Real.exp (-(rate * (R / 4)))) ∧
          ContDiffOn ℝ ∞
            (retainedCompactRecoveryCoordinates g Q (-R)
              (positiveOrdinaryAmbientDifference coordinates w u incl R))
            (Floer.closedStrip ∩ {z : Point | R / 4 ≤ z.1}) ∧
          (∀ (side : Bool) (s : ℝ), R / 4 ≤ s →
            retainedCompactRecoveryCoordinates g Q (-R)
              (positiveOrdinaryAmbientDifference coordinates w u incl R)
              (s, if side then 1 else 0) ∈ C.planes side (s - R)) ∧
          (∀ z ∈ Floer.closedStrip, R / 4 ≤ z.1 →
            let ξ := retainedCompactRecoveryCoordinates g Q (-R)
              (positiveOrdinaryAmbientDifference coordinates w u incl R)
            ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
              C.tube.tube (z + (-R, 0), ξ z) =
                stripMap ((T.frames R hR).tube.map 0) z) ∧
          (∀ (side : Bool) (s : ℝ), R / 4 ≤ s →
            let z : Point := (s, if side then 1 else 0)
            let ξ := retainedCompactRecoveryCoordinates g Q (-R)
              (positiveOrdinaryAmbientDifference coordinates w u incl R)
            let zero : Point → Fibre := fun _ ↦ 0
            let M := retainedCompactGramChange (T.frames R hR).tube C.tube 0 (-R) zero ξ
            let N := retainedCompactGramChange C.tube (T.frames R hR).tube (-R) 0 ξ zero
            MapsTo (M z) (C.planes side (s - R)) ((T.frames R hR).planes side s) ∧
              MapsTo (N z) ((T.frames R hR).planes side s) (C.planes side (s - R))) := by
  obtain ⟨U, Q, ρ, ε, B, hU, hKU, hρ, hQ, hZero, hRecover,
      hε, hερ, hB, hRegional, hTrace, rate, hrate, hgap, Bambient, hBambient, hAfter⟩ :=
    exists_positive_retainedCompact_halfStripRecoveryTrace
      T g hPhysical hLower hUpper hRate hcol
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  refine ⟨U, Q, ρ, ε, B, hU, hKU, hρ, hQ, hZero, hRecover,
    hε, hερ, hB, hRegional, hTrace, rate, hrate, hgap, Bambient, hBambient, ?_⟩
  filter_upwards [hAfter, hexp.eventually (Iio_mem_nhds hρ)] with R hAfterR hSmall
  intro hR
  obtain ⟨hValue, hJet, hSmooth, hPlane⟩ := hAfterR hR
  let e := positiveOrdinaryAmbientDifference coordinates w u incl R
  let ξ := retainedCompactRecoveryCoordinates g Q (-R) e
  have hPhysicalDifference (z : Point) :
      e z = incl (stripMap ((T.frames R hR).tube.map 0) z) -
        incl (stripMap v.map (z + (-R, 0))) := by
    change incl (stripMap (positiveBreakingPreglue coordinates w u R) z) -
      incl (stripMap u.map (z - (R, 0))) = _
    rw [show z - (R, 0) = z + (-R, 0) by
      simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero]]
    rw [(T.frames R hR).centre_map, hPhysical]
  have hRead (z : Point) (hz : z ∈ Floer.closedStrip) (hs : R / 4 ≤ z.1) :
      ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
        C.tube.tube (z + (-R, 0), ξ z) =
          stripMap ((T.frames R hR).tube.map 0) z :=
    retainedCompactRecoveryCoordinates_nativeReadback g Q ρ hRecover (-R) e z
      (stripMap ((T.frames R hR).tube.map 0) z) (hPhysicalDifference z)
      ((hValue z hz hs).trans_lt hSmall)
  refine ⟨hValue, hJet, hSmooth, hPlane, hRead, ?_⟩
  intro side s hs
  have hz : ((s, if side then 1 else 0) : Point) ∈ Floer.closedStrip := by
    cases side <;> simp [Floer.closedStrip]
  have hRec := hRead (s, if side then 1 else 0) hz hs
  have hPlane' : ξ (s, if side then 1 else 0) ∈ C.planes side (s + (-R)) := by
    simpa only [sub_eq_add_neg] using hPlane side s hs
  have hFour : (4 : ℝ) ≤ R := T.preglue_at.four_le.trans hR
  have hsCollar : 1 ≤ s := by linarith
  have hc : PositiveCollarPoint (stripParameter s) := Or.inr ⟨s, hsCollar, rfl⟩
  have hEmbedded : IsSmoothEmbedding
      (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)).model
      (sphereProductModel D) ∞
      (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)).embedding := by
    cases side
    · exact hLowerSmooth s hsCollar
    · exact hUpperSmooth s hsCollar
  have hSupport :
      (if side then upperBrane (stripParameter s) else lowerBrane (stripParameter s)).support =
        (if side then range j₁ else range j₀) := by
    cases side
    · exact ((T.frames R hR).lower_support _).trans
        ((hcol.lower_eq _ hc).trans hLower.symm)
    · exact ((T.frames R hR).upper_support _).trans
        ((hcol.upper_eq _ hc).trans hUpper.symm)
  simpa only [sub_eq_add_neg] using
    retainedCompactGramChange_boundary_mapsTo_of_embedded_support g T.coefficients
      (T.frames R hR) side s (-R) ξ hPlane' hRec.1 hRec.2 hEmbedded hSupport

end Breakings
end JainFirst.Pairwise.NativeRelativeContinuationSection
