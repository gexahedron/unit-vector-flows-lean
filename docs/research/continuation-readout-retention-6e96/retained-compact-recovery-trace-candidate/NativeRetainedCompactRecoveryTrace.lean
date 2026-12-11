module

public import JainFirst.Pairwise.NativeRetainedCompactHalfStripRecovery
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTraceRecovery
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Native.BlockF2ClosedCore

/-!
# One original retained recovery with both boundary traces

The compact physical tube and actual ambient frame retained by g supply
one native recovery Q. Its global smoothness, zero and native point
certificates are kept together with the original regional first-jet
estimate. The converse native trace theorem reads both original boundary
components into the exact original C.planes, on one ambient radius.

This is a stronger initial supplier. It makes no claim about certificates
forgotten by an arbitrary already-selected weak existential witness.
The original C, g, tube, frame, spatial radius and weight are unchanged.
No endpoint Hamiltonian or nonlinear residual is specialized or discarded.

Uncompiled source. Signed all-neck boundary attachment and the completed
cut maps remain separate steps.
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

/-- Derive the original regional estimate for any supplied native recovery
with its full original construction certificates. This does not change Q. -/
theorem exists_retainedCompact_regionalRecovery_bound_of_native
    (g : FixedSphereProductReadoutGeometry C)
    (U : Set Features) (Q : Features × Ambient → Fibre) (ρ : ℝ)
    (hU : IsOpen U)
    (hKU : range (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix) ⊆ U)
    (hρ : 0 < ρ)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (hZero : ∀ q : Square,
      Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q, 0) = 0)
    (hRecover : ∀ (q : Square) (y : Target),
      incl y - incl (v.map q) ∈ ball (0 : Ambient) ρ →
        let x := Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q,
          incl y - incl (v.map q))
        x ∈ ball (0 : Fibre) (min g.physicalCompactTube.radius C.tube.radius) ∧
          g.physicalCompactTube.tube (q, x) = y) :
    ∃ B > (0 : ℝ),
      ∀ (shift : ℝ) (e : Point → Ambient) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
        let ξ := retainedCompactRecoveryCoordinates g Q shift e
        ContDiffAt ℝ ∞ ξ z ∧
          (‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * (‖e z‖ + ‖fderiv ℝ e z‖)) ∧
          ∀ y : Target, e z = incl y - incl (stripMap v.map (z + (shift, 0))) →
            ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
              C.tube.tube (z + (shift, 0), ξ z) = y := by
  let κ := cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix
  let χ := cobordismFixedBoundary_physicalFeatures incl v.map g.ambientFrame.matrix
  have hK : IsCompact (range κ) := isCompact_range κ.continuous
  obtain ⟨A, hA, hFeatureBound⟩ := g.physicalFeature_firstJetBound
  obtain ⟨B, hB, hBound⟩ := exists_regional_fiberDifference_firstJet_bound
    Q U hU hρ hQ (range κ) hK hKU (r := ρ / 2) (A := A)
    (half_pos hρ).le (half_lt_self hρ) hA
  refine ⟨B, hB, fun shift e z hz he hsmall ↦ ?_⟩
  let a : Point → Features := fun q ↦ χ (q + (shift, 0))
  have hShift (q : Point) (hq : q ∈ Floer.closedStrip) :
      q + (shift, 0) ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0 : ℝ) 1 at hq
    change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hq
  have hzShift : z + (shift, 0) ∈ Floer.openStrip := by
    change z.2 ∈ Ioo (0 : ℝ) 1 at hz
    change (z + (shift, 0)).2 ∈ Ioo (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hz
  have haOn : ContDiffOn ℝ ∞ a Floer.closedStrip :=
    (contDiffOn_cobordismFixedBoundary_physicalFeatures incl v.map
      g.ambientFrame v.smooth).comp
        (contDiff_id.add contDiff_const).contDiffOn hShift
  have ha : ContDiffAt ℝ ∞ a z := haOn.contDiffAt (stripClosed_mem_nhds hz)
  have haK : a z ∈ range κ :=
    mem_range_self (stripParameter (z + (shift, 0)).1,
      chordParameter (z + (shift, 0)).2)
  have hDa : ‖fderiv ℝ a z‖ ≤ A := by
    have hD : fderiv ℝ a z = fderiv ℝ χ (z + (shift, 0)) :=
      fderiv_comp_add_right (shift, 0)
    rw [hD, ← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hzShift)]
    exact hFeatureBound (z + (shift, 0)) (Ioo_subset_Icc_self hzShift)
  have hp : (a z, e z) ∈ U ×ˢ ball (0 : Ambient) ρ :=
    ⟨hKU haK, mem_ball_zero_iff.mpr (hsmall.trans_lt (half_lt_self hρ))⟩
  have hξ : ContDiffAt ℝ ∞ (retainedCompactRecoveryCoordinates g Q shift e) z :=
    (hQ.contDiffAt ((hU.prod isOpen_ball).mem_nhds hp)).comp z (ha.prodMk he)
  have hJet := hBound a e z (ha.differentiableAt (by simp))
    (he.differentiableAt (by simp)) haK hsmall hDa
  have hEq : (fun q : Point ↦ Q (a q, e q) - Q (a q, 0)) =
      retainedCompactRecoveryCoordinates g Q shift e := by
    funext q
    have h0 : Q (a q, 0) = 0 := by
      dsimp only [a, χ, cobordismFixedBoundary_physicalFeatures]
      exact hZero (stripParameter (q + (shift, 0)).1, chordParameter (q + (shift, 0)).2)
    rw [h0, sub_zero]
    rfl
  change ‖(fun q : Point ↦ Q (a q, e q) - Q (a q, 0)) z‖ +
    ‖fderiv ℝ (fun q : Point ↦ Q (a q, e q) - Q (a q, 0)) z‖ ≤ _ at hJet
  rw [hEq] at hJet
  refine ⟨hξ, hJet, fun y hPhysical ↦ ?_⟩
  let q : Square :=
    (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)
  have hy : incl y - incl (v.map q) ∈ ball (0 : Ambient) ρ := by
    apply mem_ball_zero_iff.mpr
    change ‖incl y - incl (stripMap v.map (z + (shift, 0)))‖ < ρ
    rw [← hPhysical]
    exact hsmall.trans_lt (half_lt_self hρ)
  have hRec := hRecover q y hy
  change Q (κ q, e z) ∈ ball (0 : Fibre) C.tube.radius ∧
    C.tube.tube (z + (shift, 0), Q (κ q, e z)) = y
  rw [hPhysical]
  refine ⟨ball_subset_ball (min_le_right _ _) hRec.1, ?_⟩
  have hPull := C.tube.compactTube_pullback (z + (shift, 0))
    (Q (κ q, incl y - incl (v.map q)))
  rw [g.tube_compact_eq] at hPull
  exact hPull.symm.trans hRec.2

/-- The same recovered field is smooth up to either original boundary
where the actual ambient displacement lies in the supplied recovery ball. -/
theorem retainedCompactRecoveryCoordinates_contDiffOn
    (g : FixedSphereProductReadoutGeometry C)
    (U : Set Features) (Q : Features × Ambient → Fibre) (ρ shift : ℝ)
    (hKU : range (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix) ⊆ U)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (e : Point → Ambient) (he : ContDiffOn ℝ ∞ e Floer.closedStrip) :
    ContDiffOn ℝ ∞ (retainedCompactRecoveryCoordinates g Q shift e)
      (Floer.closedStrip ∩ {z | ‖e z‖ < ρ}) := by
  let χ := cobordismFixedBoundary_physicalFeatures incl v.map g.ambientFrame.matrix
  let a : Point → Features := fun q ↦ χ (q + (shift, 0))
  have hShift (q : Point) (hq : q ∈ Floer.closedStrip) :
      q + (shift, 0) ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0 : ℝ) 1 at hq
    change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hq
  have ha : ContDiffOn ℝ ∞ a Floer.closedStrip :=
    (contDiffOn_cobordismFixedBoundary_physicalFeatures incl v.map
      g.ambientFrame v.smooth).comp
        (contDiff_id.add contDiff_const).contDiffOn hShift
  have hPair : ContDiffOn ℝ ∞ (fun z ↦ (a z, e z))
      (Floer.closedStrip ∩ {z | ‖e z‖ < ρ}) :=
    (ha.mono inter_subset_left).prodMk (he.mono inter_subset_left)
  apply hQ.comp hPair
  intro z hz
  exact ⟨hKU (mem_range_self
    (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)),
    mem_ball_zero_iff.mpr hz.2⟩

/-- Choose a single native recovery together with its global smoothness,
original zero/readback certificates, regional first-jet bound and both
original boundary trace conditions. The smaller radius is ambient input
smallness; neither the original tube nor its radius is replaced. -/
theorem exists_retainedCompact_regionalRecovery_withTrace
    (g : FixedSphereProductReadoutGeometry C) :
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
          incl y - incl (v.map q)) ∈ C.planes side s) := by
  obtain ⟨U, Q, ρ, hU, hKU, hρ, hQ, hZero, hRecover⟩ :=
    g.physicalCompactTube.exists_nativeDisplacementRecovery C.tube.radius_pos
  obtain ⟨B, hB, hRegional⟩ :=
    exists_retainedCompact_regionalRecovery_bound_of_native
      g U Q ρ hU hKU hρ hQ hZero hRecover
  obtain ⟨ε₀, hε₀, hLower, hUpper⟩ :=
    g.physicalCompactTube.exists_twoSidedNativeTrace_iff
      g.ambientFrame v.atLower v.atUpper
  let ε := min (ρ / 2) ε₀
  have hε : 0 < ε := lt_min (half_pos hρ) hε₀
  have hερ : ε ≤ ρ / 2 := min_le_left _ _
  have hεtrace : ε ≤ ε₀ := min_le_right _ _
  refine ⟨U, Q, ρ, ε, B, hU, hKU, hρ, hQ, hZero, hRecover,
    hε, hερ, hB, hRegional, ?_⟩
  intro side s y hy
  dsimp only
  intro hNear
  cases side
  · change y ∈ range j₀ at hy
    let q : Square := (stripParameter s, chordStart)
    let x := Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q,
      incl y - incl (v.map q))
    change ‖incl y - incl (v.map q)‖ < ε at hNear
    change x ∈ C.planes false s
    have hyρ : incl y - incl (v.map q) ∈ ball (0 : Ambient) ρ :=
      mem_ball_zero_iff.mpr (hNear.trans_le (hερ.trans (half_le_self hρ.le)))
    have hRec : x ∈ ball (0 : Fibre) (min g.physicalCompactTube.radius C.tube.radius) ∧
        g.physicalCompactTube.tube (q, x) = y := hRecover q y hyρ
    have hDisplacement :
        incl (g.physicalCompactTube.tube (q, x)) - incl (v.map q) ∈
          ball (0 : Ambient) ε₀ := by
      rw [hRec.2]
      exact mem_ball_zero_iff.mpr (hNear.trans_le hεtrace)
    have hSide : g.physicalCompactTube.tube (q, x) ∈ range j₀ := by
      rw [hRec.2]
      exact hy
    rw [g.planes_eq_original]
    exact (hLower (stripParameter s) _ (v.atLower _).choose_spec x
      (ball_subset_ball (min_le_left _ _) hRec.1) hDisplacement).1 hSide
  · change y ∈ range j₁ at hy
    let q : Square := (stripParameter s, chordFinish)
    let x := Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q,
      incl y - incl (v.map q))
    change ‖incl y - incl (v.map q)‖ < ε at hNear
    change x ∈ C.planes true s
    have hyρ : incl y - incl (v.map q) ∈ ball (0 : Ambient) ρ :=
      mem_ball_zero_iff.mpr (hNear.trans_le (hερ.trans (half_le_self hρ.le)))
    have hRec : x ∈ ball (0 : Fibre) (min g.physicalCompactTube.radius C.tube.radius) ∧
        g.physicalCompactTube.tube (q, x) = y := hRecover q y hyρ
    have hDisplacement :
        incl (g.physicalCompactTube.tube (q, x)) - incl (v.map q) ∈
          ball (0 : Ambient) ε₀ := by
      rw [hRec.2]
      exact mem_ball_zero_iff.mpr (hNear.trans_le hεtrace)
    have hSide : g.physicalCompactTube.tube (q, x) ∈ range j₁ := by
      rw [hRec.2]
      exact hy
    rw [g.planes_eq_original]
    exact (hUpper (stripParameter s) _ (v.atUpper _).choose_spec x
      (ball_subset_ball (min_le_left _ _) hRec.1) hDisplacement).1 hSide

end JainFirst.Pairwise.NativeRelativeContinuationSection
