module

public import JainFirst.Pairwise.NativeRetainedCompactRecoveryTrace
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Original retained recovery on both complete endpoint half-strips

Choose one recovery with its original construction certificates and use
the actual endpoint collars to attach both boundary traces on the complete
quarter half-strip. Every global certificate remains attached to the same Q.
Smoothness includes the closed strip where the ambient input stays small.

The full boundary support identities are explicit: equality of the central
maps alone does not identify their whole boundary branes. These identities
are already part of the original retained endpoint geometry; no inverse,
coefficient-error estimate or trace conclusion is assumed.

Uncompiled source. The completed cutoff comparison and full one-phase
sliced inverse remain separate obligations.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => (EuclideanSpace ℝ (Fin 2))

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → R²)
local notation "Ambient" => (D → Vec3)
local notation "Features" => (CobordismFixedBoundaryFeatures (D → R²) (D → Vec3))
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

private theorem retainedTrace_ambientDifference_contDiffOn
    (m n : C(Square, Target))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞
      (stripMap m) Floer.closedStrip)
    (hn : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞
      (stripMap n) Floer.closedStrip)
    (shift : ℝ) :
    ContDiffOn ℝ ∞
      (fun q : Point ↦ incl (stripMap m q) - incl (stripMap n (q + (shift, 0))))
      Floer.closedStrip := by
  have hmA : ContDiffOn ℝ ∞ (incl ∘ stripMap m) Floer.closedStrip :=
    ((cobordismFixedBoundary_sphereProductInclusion D).contMDiff.comp_contMDiffOn hm).contDiffOn
  have hnA : ContDiffOn ℝ ∞ (incl ∘ stripMap n) Floer.closedStrip :=
    ((cobordismFixedBoundary_sphereProductInclusion D).contMDiff.comp_contMDiffOn hn).contDiffOn
  have hShift (q : Point) (hq : q ∈ Floer.closedStrip) :
      q + (shift, 0) ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0 : ℝ) 1 at hq
    change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hq
  exact hmA.sub (hnA.comp (contDiff_id.add contDiff_const).contDiffOn hShift)

private theorem retainedTrace_boundary_shift_square (side : Bool) (s shift : ℝ) :
    (stripParameter (((s, if side then 1 else 0) : Point) + (shift, 0)).1,
      chordParameter (((s, if side then 1 else 0) : Point) + (shift, 0)).2) =
        (stripParameter (s + shift), if side then chordFinish else chordStart) := by
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  refine Prod.ext rfl ?_
  cases side
  · exact projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) chordStart.property
  · exact projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) chordFinish.property

section Breakings

variable {A : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {middle outer : HamiltonianChord A L₀ L₁}
  {coordinates : ChordFlowCoordinates A L₀ L₁ middle.val V}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}

/-- The same original recovery, its global certificates and actual
negative boundary traces are fixed before every sufficiently large neck.
The radius, weight, frame family and both whole endpoint supports are retained. -/
theorem exists_negative_retainedCompact_halfStripRecoveryTrace
    {input : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper input middle.val} {u : Strip A middle outer}
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u)
    (g : FixedSphereProductReadoutGeometry C) (hPhysical : v.map = u.map)
    (hLower : range j₀ = L₀) (hUpper : range j₁ = L₁)
    (hRate : EndpointRateSupplier A L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper A L₀ L₁) :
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
        ∀ᶠ R in atTop, ∀ _hR : T.start ≤ R,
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
              (s, if side then 1 else 0) ∈ C.planes side (s + R)) := by
  obtain ⟨U, Q, ρ, ε, B, hU, hKU, hρ, hQ, hZero, hRecover,
      hε, hερ, hB, hRegional, hTrace⟩ :=
    exists_retainedCompact_regionalRecovery_withTrace g
  obtain ⟨rate, hrate, hgap, Bambient, hBambient, hAmbient⟩ :=
    exists_negative_ordinaryAmbientDifference_halfStrip coordinates w u incl
      T.preglue_at hRate hcol
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  refine ⟨U, Q, ρ, ε, B, hU, hKU, hρ, hQ, hZero, hRecover,
    hε, hερ, hB, hRegional, hTrace, rate, hrate, hgap, Bambient, hBambient, ?_⟩
  filter_upwards [hAmbient, hexp.eventually (Iio_mem_nhds hε)]
    with R hAmbientR hsmall
  intro hR
  let e := negativeOrdinaryAmbientDifference coordinates w u incl R
  have he : ContDiffOn ℝ ∞ e Floer.closedStrip :=
    retainedTrace_ambientDifference_contDiffOn
      (negativeBreakingPreglue coordinates w u R) u.map
      (T.preglue_at.at_length R hR).smooth u.smooth R
  have hSmooth : ContDiffOn ℝ ∞
      (retainedCompactRecoveryCoordinates g Q R e)
      (Floer.closedStrip ∩ {z : Point | z.1 ≤ -(R / 4)}) := by
    apply (retainedCompactRecoveryCoordinates_contDiffOn
      g U Q ρ R hKU hQ e he).mono
    intro z hz
    refine ⟨hz.1, ?_⟩
    exact (hAmbientR.1 z hz.1 hz.2).trans_lt
      (hsmall.trans_le (hερ.trans (half_le_self hρ.le)))
  refine ⟨hAmbientR.1, hAmbientR.2, hSmooth, ?_⟩
  intro side s hs
  have hFour : (4 : ℝ) ≤ R := T.preglue_at.four_le.trans hR
  have hsCollar : s ≤ 0 := by linarith
  have hc : NegativeCollarPoint (stripParameter s) := Or.inr ⟨s, hsCollar, rfl⟩
  let z : Point := (s, if side then 1 else 0)
  let y : Target := stripMap ((T.frames R hR).tube.map 0) z
  let q : Square := (stripParameter (s + R), if side then chordFinish else chordStart)
  have hz : z ∈ Floer.closedStrip := by cases side <;> simp [z, Floer.closedStrip]
  have hy : y ∈ (if side then range j₁ else range j₀) := by
    change stripMap ((T.frames R hR).tube.map 0) z ∈ _
    rw [(T.frames R hR).centre_map]
    cases side
    · change negativeBreakingPreglue coordinates w u R
        (stripParameter s, chordParameter 0) ∈ range j₀
      rw [hLower,
        show chordParameter 0 = chordStart from projIcc_of_mem _ chordStart.property]
      have h := (T.preglue_at.at_length R hR).atLower (stripParameter s)
      rw [hcol.lower_eq _ hc] at h
      exact h
    · change negativeBreakingPreglue coordinates w u R
        (stripParameter s, chordParameter 1) ∈ range j₁
      rw [hUpper,
        show chordParameter 1 = chordFinish from projIcc_of_mem _ chordFinish.property]
      have h := (T.preglue_at.at_length R hR).atUpper (stripParameter s)
      rw [hcol.upper_eq _ hc] at h
      exact h
  have hq :
      (stripParameter (z + (R, 0)).1, chordParameter (z + (R, 0)).2) = q :=
    retainedTrace_boundary_shift_square side s R
  have hDifference : e z = incl y - incl (v.map q) := by
    change incl (stripMap (negativeBreakingPreglue coordinates w u R) z) -
      incl (stripMap u.map (z + (R, 0))) = _
    dsimp only [y]
    rw [(T.frames R hR).centre_map, hPhysical]
    change incl (stripMap (negativeBreakingPreglue coordinates w u R) z) -
      incl (u.map (stripParameter (z + (R, 0)).1, chordParameter (z + (R, 0)).2)) =
        incl (stripMap (negativeBreakingPreglue coordinates w u R) z) - incl (u.map q)
    rw [hq]
  have hNear : ‖incl y - incl (v.map q)‖ < ε := by
    rw [← hDifference]
    exact (hAmbientR.1 z hz hs).trans_lt hsmall
  have hRead := hTrace side (s + R) y hy hNear
  change Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix
      (stripParameter (z + (R, 0)).1, chordParameter (z + (R, 0)).2),
    e z) ∈ C.planes side (s + R)
  rw [hq, hDifference]
  exact hRead

/-- The same original recovery, its global certificates and actual
positive boundary traces are fixed before every sufficiently large neck.
The radius, weight, frame family and both whole endpoint supports are retained. -/
theorem exists_positive_retainedCompact_halfStripRecoveryTrace
    {output : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper middle.val output} {u : Strip A outer middle}
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u)
    (g : FixedSphereProductReadoutGeometry C) (hPhysical : v.map = u.map)
    (hLower : range j₀ = L₀) (hUpper : range j₁ = L₁)
    (hRate : EndpointRateSupplier A L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper A L₀ L₁) :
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
        ∀ᶠ R in atTop, ∀ _hR : T.start ≤ R,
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
              (s, if side then 1 else 0) ∈ C.planes side (s - R)) := by
  obtain ⟨U, Q, ρ, ε, B, hU, hKU, hρ, hQ, hZero, hRecover,
      hε, hερ, hB, hRegional, hTrace⟩ :=
    exists_retainedCompact_regionalRecovery_withTrace g
  obtain ⟨rate, hrate, hgap, Bambient, hBambient, hAmbient⟩ :=
    exists_positive_ordinaryAmbientDifference_halfStrip coordinates w u incl
      T.preglue_at hRate hcol
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  refine ⟨U, Q, ρ, ε, B, hU, hKU, hρ, hQ, hZero, hRecover,
    hε, hερ, hB, hRegional, hTrace, rate, hrate, hgap, Bambient, hBambient, ?_⟩
  filter_upwards [hAmbient, hexp.eventually (Iio_mem_nhds hε)]
    with R hAmbientR hsmall
  intro hR
  let e := positiveOrdinaryAmbientDifference coordinates w u incl R
  have he : ContDiffOn ℝ ∞ e Floer.closedStrip := by
    change ContDiffOn ℝ ∞ (fun q : Point ↦
      incl (stripMap (positiveBreakingPreglue coordinates w u R) q) -
        incl (stripMap u.map (q - (R, 0)))) Floer.closedStrip
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
      retainedTrace_ambientDifference_contDiffOn
        (positiveBreakingPreglue coordinates w u R) u.map
        (T.preglue_at.at_length R hR).smooth u.smooth (-R)
  have hSmooth : ContDiffOn ℝ ∞
      (retainedCompactRecoveryCoordinates g Q (-R) e)
      (Floer.closedStrip ∩ {z : Point | R / 4 ≤ z.1}) := by
    apply (retainedCompactRecoveryCoordinates_contDiffOn
      g U Q ρ (-R) hKU hQ e he).mono
    intro z hz
    refine ⟨hz.1, ?_⟩
    exact (hAmbientR.1 z hz.1 hz.2).trans_lt
      (hsmall.trans_le (hερ.trans (half_le_self hρ.le)))
  refine ⟨hAmbientR.1, hAmbientR.2, hSmooth, ?_⟩
  intro side s hs
  have hFour : (4 : ℝ) ≤ R := T.preglue_at.four_le.trans hR
  have hsCollar : 1 ≤ s := by linarith
  have hc : PositiveCollarPoint (stripParameter s) := Or.inr ⟨s, hsCollar, rfl⟩
  let z : Point := (s, if side then 1 else 0)
  let y : Target := stripMap ((T.frames R hR).tube.map 0) z
  let q : Square := (stripParameter (s - R), if side then chordFinish else chordStart)
  have hz : z ∈ Floer.closedStrip := by cases side <;> simp [z, Floer.closedStrip]
  have hy : y ∈ (if side then range j₁ else range j₀) := by
    change stripMap ((T.frames R hR).tube.map 0) z ∈ _
    rw [(T.frames R hR).centre_map]
    cases side
    · change positiveBreakingPreglue coordinates w u R
        (stripParameter s, chordParameter 0) ∈ range j₀
      rw [hLower,
        show chordParameter 0 = chordStart from projIcc_of_mem _ chordStart.property]
      have h := (T.preglue_at.at_length R hR).atLower (stripParameter s)
      rw [hcol.lower_eq _ hc] at h
      exact h
    · change positiveBreakingPreglue coordinates w u R
        (stripParameter s, chordParameter 1) ∈ range j₁
      rw [hUpper,
        show chordParameter 1 = chordFinish from projIcc_of_mem _ chordFinish.property]
      have h := (T.preglue_at.at_length R hR).atUpper (stripParameter s)
      rw [hcol.upper_eq _ hc] at h
      exact h
  have hq :
      (stripParameter (z + (-R, 0)).1, chordParameter (z + (-R, 0)).2) = q := by
    simpa only [z, q, sub_eq_add_neg] using retainedTrace_boundary_shift_square side s (-R)
  have hDifference : e z = incl y - incl (v.map q) := by
    change incl (stripMap (positiveBreakingPreglue coordinates w u R) z) -
      incl (stripMap u.map (z - (R, 0))) = _
    rw [show z - (R, 0) = z + (-R, 0) by
      simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero]]
    dsimp only [y]
    rw [(T.frames R hR).centre_map, hPhysical]
    change incl (stripMap (positiveBreakingPreglue coordinates w u R) z) -
      incl (u.map (stripParameter (z + (-R, 0)).1, chordParameter (z + (-R, 0)).2)) =
        incl (stripMap (positiveBreakingPreglue coordinates w u R) z) - incl (u.map q)
    rw [hq]
  have hNear : ‖incl y - incl (v.map q)‖ < ε := by
    rw [← hDifference]
    exact (hAmbientR.1 z hz hs).trans_lt hsmall
  have hRead := hTrace side (s - R) y hy hNear
  change Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix
      (stripParameter (z + (-R, 0)).1, chordParameter (z + (-R, 0)).2),
    e z) ∈ C.planes side (s - R)
  rw [hq, hDifference]
  exact hRead

end Breakings

end JainFirst.Pairwise.NativeRelativeContinuationSection
