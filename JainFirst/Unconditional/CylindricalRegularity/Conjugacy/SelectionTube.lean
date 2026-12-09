module

public import JainFirst.Pairwise.CobordismFixedBoundaryCentreReadout
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.TubeSmooth
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialCoefficients

/-!
# The selected section, read through the same residual readout (package X5, step C2)

For a weighted spatial section `C` of the fixed-boundary cobordism frame (compact tube `T`, ambient frame
`F` of the strip map `u₀`), its tube on the strip is `selectionTube T (z, x) = Λ (χ z, x)`
(`Λ = T.smoothReadout`, `χ` the physical features). Then

* `selectionTube_zero`, `vertical_selectionTube_zero`: the centre is the embedded strip and the fibre
  derivative there is the frame matrix `F.matrix`;
* `hasFDerivAt_selection_centreSymbol`: almost everywhere, the centre symbol of `C` is exactly the
  derivative at the zero jet of `tubeResidual Jt (selectionTube T) z` with the section's own ambient
  structure `Jt = spatialAmbientStructure i C.normalize A.complexStructure`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CylindricalRegularity.Conjugacy

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Floer.V4 (fiberDerivative spatialAmbientStructure)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selection's tube on the strip. -/
def selectionTube (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix) : Point × E → W :=
  fun p ↦ T.smoothReadout (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix p.1, p.2)

variable (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
theorem contDiffOn_selectionTube (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip) :
    ContDiffOn ℝ ∞ (selectionTube T) (closedStrip ×ˢ univ) := by
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ F hu
  exact T.readout_smooth.comp_contDiffOn
    ((hχ.comp contDiffOn_fst fun _ hp ↦ (Set.mem_prod.1 hp).1).prodMk contDiffOn_snd)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
theorem selectionTube_zero (z : Point) : selectionTube T (z, 0) = i (stripMap u₀ z) := by
  have h := T.exact_readout (stripParameter z.1, chordParameter z.2) 0 (mem_ball_self T.radius_pos)
  rw [T.center_eq] at h
  exact h.symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
theorem vertical_selectionTube (z : Point) (x : E) :
    vertical (selectionTube T) z x =
      fiberDerivative T.smoothReadout (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z, x) := by
  have hd := (T.readout_smooth.differentiable (by simp)
    (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z) x)
  rw [vertical, show (fun y ↦ selectionTube T (z, y)) =
    T.smoothReadout ∘ Prod.mk (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z) from rfl,
    hd.fderiv]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
theorem vertical_selectionTube_zero (z : Point) :
    vertical (selectionTube T) z 0 = F.matrix (stripParameter z.1, chordParameter z.2) := by
  rw [vertical_selectionTube]
  exact T.center_deriv _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
theorem horizontal_selectionTube {z : Point} (hz : z ∈ openStrip)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip) (x : E) (v : Point) :
    horizontal (selectionTube T) z x v =
      fderiv ℝ T.smoothReadout (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z, x)
        (fderiv ℝ (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix) z v, 0) := by
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ F hu
  have hχd : DifferentiableAt ℝ (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix) z :=
    ((hχ z (Ioo_subset_Icc_self hz)).contDiffAt (closedStrip_mem_nhds hz)).differentiableAt
      (by simp)
  have hd := (T.readout_smooth.differentiable (by simp)
    (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z, x)).hasFDerivAt.comp z
      (hχd.hasFDerivAt.prodMk (hasFDerivAt_const x z))
  rw [horizontal, show (fun w' ↦ selectionTube T (w', x)) =
    T.smoothReadout ∘ fun w' ↦ (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix w', x) from rfl,
    hd.fderiv]
  rfl

/-- **The selected centre symbol is the derivative of the same residual readout.** -/
theorem hasFDerivAt_selection_centreSymbol
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip) :
    ∀ᵐ z ∂μ, HasFDerivAt
      (tubeResidual (spatialAmbientStructure i C.normalize A.complexStructure) (selectionTube T) z)
      (C.centreSymbol z) (0 : E × E × E) := by
  filter_upwards [C.centreSymbol_ae, openStrip_ae] with z hσ hz
  have hzc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hn : closedStrip ∈ 𝓝 z := closedStrip_mem_nhds hz
  have hbg : C.background z = (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z,
      fderiv ℝ (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix) z) := by
    rw [C.background_exact z hzc, cobordismFixedBoundary_spatialJetAt, fderivWithin_of_mem_nhds hn]
  have hbU : C.background z ∈ C.U := C.background_mem (subset_closure (mem_range_self z))
  have hinj (x : E) (hx : x ∈ ball (0 : E) C.S.radius) : Injective (fiberDerivative T.smoothReadout
      (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z, x)) := by
    have h := (C.coefficientDomain (show (C.background z, x) ∈ C.U ×ˢ ball 0 C.S.radius from
      ⟨hbU, hx⟩)).1
    have h' : Injective (fiberDerivative T.smoothReadout ((C.background z).1, x)) := h
    rw [hbg] at h'
    exact h'
  have htime : (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z).1 = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hzc)
  have hkey (q : E × E × E) (hq : q.1 ∈ ball (0 : E) C.S.radius) :
      tubeResidual (spatialAmbientStructure i C.normalize A.complexStructure) (selectionTube T) z q =
        q.2.1 + C.principal (C.background z, q.1) q.2.2 + C.zerothResidual (C.background z, q.1) := by
    rw [C.principal_eq, C.zerothResidual_eq, hbg]
    have hL := cobordismFixedBoundary_smoothLeftInverse_left _ (hinj q.1 hq)
    have hH (v : Point) : horizontal (selectionTube T) z q.1 v =
        cobordismFixedBoundary_horizontal T.smoothReadout
          ((cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z,
            fderiv ℝ (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix) z), q.1) v := by
      rw [horizontal_selectionTube T hz hu]
      rfl
    have htv : cobordismFixedBoundary_timedValue T.smoothReadout
        ((cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z,
          fderiv ℝ (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix) z), q.1) =
        (z.2, selectionTube T (z, q.1)) :=
      Prod.ext htime rfl
    simp only [tubeResidual, tubeAmbientResidual, cobordismFixedBoundary_principal,
      cobordismFixedBoundary_zerothResidual, cobordismFixedBoundary_globalReadout,
      cobordismFixedBoundary_valueFeature, vertical_selectionTube, hH, htv,
      ContinuousLinearMap.comp_apply, map_add]
    rw [hL q.2.1]
    abel
  -- the derivative of the explicit expression
  have hmem : (C.background z, (0 : E)) ∈ C.U ×ˢ ball (0 : E) C.S.radius :=
    ⟨hbU, mem_ball_self C.S.radius_pos⟩
  have hnb : C.U ×ˢ ball (0 : E) C.S.radius ∈ 𝓝 (C.background z, (0 : E)) :=
    (C.U_open.prod isOpen_ball).mem_nhds hmem
  have hP : HasFDerivAt (fun x : E ↦ C.principal (C.background z, x))
      (fderiv ℝ (fun x : E ↦ C.principal (C.background z, x)) 0) 0 :=
    (((C.principal_smooth.contDiffAt hnb).differentiableAt (by simp)).comp (0 : E)
      ((hasFDerivAt_const (C.background z) (0 : E)).prodMk
        (hasFDerivAt_id (0 : E))).differentiableAt).hasFDerivAt
  have hZ : HasFDerivAt (fun x : E ↦ C.zerothResidual (C.background z, x))
      (fderiv ℝ (fun x : E ↦ C.zerothResidual (C.background z, x)) 0) 0 :=
    (((C.zerothResidual_smooth.contDiffAt hnb).differentiableAt (by simp)).comp (0 : E)
      ((hasFDerivAt_const (C.background z) (0 : E)).prodMk
        (hasFDerivAt_id (0 : E))).differentiableAt).hasFDerivAt
  have h1 : HasFDerivAt (fun q : E × E × E ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))) 0 :=
    ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).hasFDerivAt
  have h3 : HasFDerivAt (fun q : E × E × E ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))) 0 :=
    ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).hasFDerivAt
  have h2 := (hP.comp (f := fun q : E × E × E ↦ q.1) (0 : E × E × E) hasFDerivAt_fst).clm_apply h3
  have h4 := hZ.comp (f := fun q : E × E × E ↦ q.1) (0 : E × E × E) hasFDerivAt_fst
  have hG := (h1.add h2).add h4
  have hev : tubeResidual (spatialAmbientStructure i C.normalize A.complexStructure)
      (selectionTube T) z =ᶠ[𝓝 (0 : E × E × E)] fun q ↦
      q.2.1 + C.principal (C.background z, q.1) q.2.2 + C.zerothResidual (C.background z, q.1) := by
    have hc : Tendsto (fun q : E × E × E ↦ q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
    filter_upwards [hc.eventually (isOpen_ball.mem_nhds (mem_ball_self C.S.radius_pos))] with q hq
    exact hkey q hq
  refine (hG.congr_of_eventuallyEq hev).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
  rw [hσ q]
  simp
