module

public import JainFirst.Pairwise.CobordismFixedBoundaryCentreMixedJets
public import JainFirst.Pairwise.CobordismFixedBoundaryCentreReadout
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Compare the actual ambient residual with a second physical tube
along the native strip. The comparison is made before the inverse
vertical readout, at the retained centre. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold
open JainFirst.Floer JainFirst.Floer.V4

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

/-- Realize a value readout as a tube parametrized by the physical strip. -/
def fixedBoundaryPhysicalTube (Λ : Features × E → W) (χ : Point → Features)
    (p : Point × E) : W := Λ (χ p.1,p.2)

/-- The horizontal and vertical directions of the physical tube are the
derivatives of the same original feature and state maps. -/
theorem fixedBoundaryPhysicalTube_fderiv_apply
    {Λ : Features × E → W} {χ : Point → Features} {z : Point} {x : E}
    (hΛ : DifferentiableAt ℝ Λ (χ z,x)) (hχ : DifferentiableAt ℝ χ z)
    (q : Point × E) :
    fderiv ℝ (fixedBoundaryPhysicalTube Λ χ) (z,x) q =
      fderiv ℝ Λ (χ z,x) (fderiv ℝ χ z q.1,q.2) := by
  have hh := (hχ.hasFDerivAt.comp (z,x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (z,x)))).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (z,x)))
  have h := hΛ.hasFDerivAt.comp (z,x) hh
  change HasFDerivAt (fixedBoundaryPhysicalTube Λ χ) _ (z,x) at h
  rw [h.fderiv]
  rfl

/-- The actual ambient zeroth-order residual is already the physical
tube residual; the time in the compatible structure is held at the
actual feature time, not changed with the state. -/
theorem fixedBoundaryPhysicalTube_ambientResidual_eq
    {Λ : Features × E → W} {χ : Point → Features}
    (J : ℝ × W → W →L[ℝ] W) (z : Point)
    (hΛ : ContDiff ℝ ∞ Λ) (hχ : DifferentiableAt ℝ χ z) :
    cobordismFixedBoundary_ambientZerothResidual Λ J (χ z, fderiv ℝ χ z) =
      tubeAmbientResidual (fixedBoundaryPhysicalTube Λ χ) (fun u ↦ J ((χ z).1,u))
        z (1,0) (0,1) := by
  funext x
  unfold cobordismFixedBoundary_ambientZerothResidual tubeAmbientResidual
  rw [fixedBoundaryPhysicalTube_fderiv_apply (hΛ.differentiable (by simp) _) hχ,
      fixedBoundaryPhysicalTube_fderiv_apply (hΛ.differentiable (by simp) _) hχ]
  rfl

/-- At the centre the physical residual is differentiable in state,
including the time-frozen ambient principal on its local domain. -/
theorem tubeAmbientResidual_differentiableAt
    {Λ : Point × E → W} {J : W → W →L[ℝ] W} (z s t : Point)
    (hΛ : ContDiffAt ℝ ∞ Λ (z,0)) (hJ : ContDiffAt ℝ ∞ J (Λ (z,0))) :
    DifferentiableAt ℝ (tubeAmbientResidual Λ J z s t) 0 := by
  let val (x : E) := Λ (z,x)
  let jet (w : Point) (x : E) := fderiv ℝ Λ (z,x) (w,0)
  have he : ContDiffAt ℝ ∞ (fun x : E ↦ (z,x)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hv : DifferentiableAt ℝ val 0 := (hΛ.comp 0 he).differentiableAt (by simp)
  have hJet (w : Point) : DifferentiableAt ℝ (jet w) 0 :=
    ((ContinuousLinearMap.apply ℝ W (w,(0 : E))).differentiableAt.comp 0
      (((hΛ.fderiv_right (m := ∞) (by simp)).comp (0 : E) he).differentiableAt (by simp)))
  exact (hJet s).add ((hJ.differentiableAt (by simp)).comp (0 : E) hv |>.clm_apply (hJet t))

/-- A comparison physical tube with the same centre and vertical state
frame along the strip gives the derivative of the original ambient
residual, without choosing its own inverse vertical readout. -/
theorem fixedBoundaryPhysicalTube_ambientResidual_fderiv_eq
    {Λ : Features × E → W} {χ : Point → Features} {Ψ : Point × E → W}
    {J : ℝ × W → W →L[ℝ] W} (z : Point)
    (hΛ : ContDiff ℝ ∞ Λ) (hχ : ContDiffAt ℝ ∞ χ z)
    (hΨ : ContDiffAt ℝ ∞ Ψ (z,0)) (hJ : ContDiffAt ℝ ∞ J ((χ z).1,Λ (χ z,0)))
    (hCentre : (fun y : Point ↦ Λ (χ y,0)) =ᶠ[nhds z] (fun y ↦ Ψ (y,0)))
    (hFrame : ∀ v : E, (fun y : Point ↦ fderiv ℝ Λ (χ y,0) (0,v)) =ᶠ[nhds z]
      (fun y ↦ fderiv ℝ Ψ (y,0) (0,v))) :
    fderiv ℝ (cobordismFixedBoundary_ambientZerothResidual Λ J (χ z,fderiv ℝ χ z)) 0 =
      fderiv ℝ (tubeAmbientResidual Ψ (fun u ↦ J ((χ z).1,u)) z (1,0) (0,1)) 0 := by
  rw [fixedBoundaryPhysicalTube_ambientResidual_eq J z hΛ (hχ.differentiableAt (by simp))]
  have hh : ContDiffAt ℝ ∞ (fixedBoundaryPhysicalTube Λ χ) (z,0) :=
    hΛ.contDiffAt.comp (z,0)
      ((hχ.comp (z,0) contDiff_fst.contDiffAt).prodMk contDiff_snd.contDiffAt)
  have hc : ContDiffAt ℝ ∞ (fun u : W ↦ J ((χ z).1,u)) (Λ (χ z,0)) :=
    hJ.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  apply tubeAmbientResidual_centre_fderiv_congr_local z hh hΨ hc _ _ hCentre
  intro v
  have hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ χ y :=
    ((hχ.of_le (m := 1) (by simp)).eventually (by simp)).mono
      (fun _ hy ↦ hy.differentiableAt (by simp))
  filter_upwards [hd, hFrame v] with y hy he
  rw [fixedBoundaryPhysicalTube_fderiv_apply (hΛ.differentiable (by simp) _) hy, map_zero]
  exact he

section OriginalSection
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

local notation "Square" => (ChordInterval × ChordInterval)

variable {H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace CobordismFixedBoundarySpatialSectionData

variable (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
include C

local notation "Λ" => T.smoothReadout
local notation "J" => spatialAmbientStructure i C.normalize A.complexStructure
local notation "χ" => cobordismFixedBoundary_physicalFeatures i u₀ F.matrix

/-- On the full open strip, one can compute the unprojected first-order
term of the retained section in any local physical tube with the
original centre and frame. No smoothness away from the actual ambient
normalization domain is needed. -/
theorem ambientZerothResidual_hasFDerivAt_of_matching_physical_tube
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip)
    (z : Point) (hz : z ∈ openStrip) {Ψ : Point × E → W}
    (hΨ : ContDiffAt ℝ ∞ Ψ (z,0))
    (hCentre : (fun y : Point ↦ i (stripMap u₀ y)) =ᶠ[nhds z] (fun y ↦ Ψ (y,0)))
    (hFrame : ∀ v : E, (fun y : Point ↦ F.matrix (stripParameter y.1, chordParameter y.2) v)
      =ᶠ[nhds z] (fun y ↦ fderiv ℝ Ψ (y,0) (0,v))) :
    HasFDerivAt (cobordismFixedBoundary_ambientZerothResidual Λ J (C.background z))
      (fderiv ℝ (tubeAmbientResidual Ψ (fun u ↦ J (z.2,u)) z (1,0) (0,1)) 0) 0 := by
  have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hn : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hχ : ContDiffAt ℝ ∞ χ z :=
    ((contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ F hu) z hc).contDiffAt hn
  have hΛ₀ (y : Point) : Λ (χ y,0) = i (stripMap u₀ y) := by
    have hh := (T.exact_readout (stripParameter y.1, chordParameter y.2)
      0 (mem_ball_self T.radius_pos)).symm
    rw [T.center_eq] at hh
    exact hh
  have ht : (χ z).1 = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hc)
  have hmem : (z.2,i (stripMap u₀ z)) ∈ (univ : Set ℝ) ×ˢ C.O :=
    ⟨mem_univ _, C.ambientInclusion (mem_range_self _)⟩
  have hJ : ContDiffAt ℝ ∞ J ((χ z).1,Λ (χ z,0)) := by
    rw [ht, hΛ₀]
    exact (contDiffOn_spatialAmbientStructure i C.normalize A.complexStructure C.O_open
      i.contMDiff C.normalize_smooth _ hmem).contDiffAt
        ((isOpen_univ.prod C.O_open).mem_nhds hmem)
  have hD (v : E) (y : Point) :
      fderiv ℝ Λ (χ y,0) (0,v) = F.matrix (stripParameter y.1, chordParameter y.2) v := by
    change Floer.V4.fiberDerivative Λ (χ y,0) v = _
    unfold cobordismFixedBoundary_physicalFeatures
    rw [T.center_deriv (stripParameter y.1, chordParameter y.2)]
  have he := fixedBoundaryPhysicalTube_ambientResidual_fderiv_eq z T.readout_smooth hχ hΨ hJ
    (Filter.EventuallyEq.trans (Filter.Eventually.of_forall hΛ₀) hCentre)
    (fun v ↦ by
      filter_upwards [hFrame v] with y hy
      exact (hD v y).trans hy)
  rw [ht] at he
  rw [C.background_exact _ hc]
  change HasFDerivAt (cobordismFixedBoundary_ambientZerothResidual Λ J
    (χ z, fderivWithin ℝ χ closedStrip z)) _ 0
  rw [fderivWithin_of_mem_nhds hn, ← he,
    fixedBoundaryPhysicalTube_ambientResidual_eq J z T.readout_smooth
      (hχ.differentiableAt (by simp))]
  have hP : ContDiffAt ℝ ∞ (fixedBoundaryPhysicalTube Λ χ) (z,0) :=
    T.readout_smooth.contDiffAt.comp (z,0)
      ((hχ.comp (z,0) contDiff_fst.contDiffAt).prodMk contDiff_snd.contDiffAt)
  have hJ' : ContDiffAt ℝ ∞ (fun u : W ↦ J ((χ z).1,u)) (Λ (χ z,0)) :=
    hJ.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  exact (tubeAmbientResidual_differentiableAt z (1,0) (0,1) hP hJ').hasFDerivAt

/-- A comparison made in the chosen physical frame feeds the exact
symbol of the original weighted section. The strip equation supplies
the zero at which the inverse readout contributes no first variation. -/
theorem centreSymbol_ae_of_matching_physical_tubes
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (hu : u.map = u₀)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (K L : Point → E →L[ℝ] E)
    (hK : ∀ᵐ z ∂ν, ∀ v,
      J (cobordismFixedBoundary_timedValue Λ (C.background z,0))
        (fiberDerivative Λ ((C.background z).1,0) v) =
          fiberDerivative Λ ((C.background z).1,0) (K z v))
    (hModel : ∀ᵐ z ∂ν, ∃ Ψ : Point × E → W,
      ContDiffAt ℝ ∞ Ψ (z,0) ∧
      (fun y : Point ↦ i (stripMap u₀ y)) =ᶠ[nhds z] (fun y ↦ Ψ (y,0)) ∧
      (∀ v : E, (fun y : Point ↦ F.matrix (stripParameter y.1, chordParameter y.2) v)
        =ᶠ[nhds z] (fun y ↦ fderiv ℝ Ψ (y,0) (0,v))) ∧
      fderiv ℝ (tubeAmbientResidual Ψ (fun v ↦ J (z.2,v)) z (1,0) (0,1)) 0 =
        (fiberDerivative Λ ((C.background z).1,0)).comp (L z)) :
    ∀ᵐ z ∂ν, ∀ q : E × E × E,
      C.centreSymbol z q = q.2.1 + K z q.2.2 + L z q.1 := by
  refine C.centreSymbol_ae_of_strip u hu hZero K L hK ?_
  have hU : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip := hu ▸ u.smooth
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet,
    hModel] with z hz hM
  obtain ⟨Ψ, hΨ, hCentre, hFrame, hD⟩ := hM
  exact hD ▸ C.ambientZerothResidual_hasFDerivAt_of_matching_physical_tube hU z hz
    hΨ hCentre hFrame

end CobordismFixedBoundarySpatialSectionData

end OriginalSection

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.fixedBoundaryPhysicalTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.fixedBoundaryPhysicalTube

/-- info: 'JainFirst.Pairwise.fixedBoundaryPhysicalTube_fderiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.fixedBoundaryPhysicalTube_fderiv_apply

/-- info: 'JainFirst.Pairwise.fixedBoundaryPhysicalTube_ambientResidual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.fixedBoundaryPhysicalTube_ambientResidual_eq

/-- info: 'JainFirst.Pairwise.tubeAmbientResidual_differentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeAmbientResidual_differentiableAt

/-- info: 'JainFirst.Pairwise.fixedBoundaryPhysicalTube_ambientResidual_fderiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.fixedBoundaryPhysicalTube_ambientResidual_fderiv_eq

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.ambientZerothResidual_hasFDerivAt_of_matching_physical_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.ambientZerothResidual_hasFDerivAt_of_matching_physical_tube

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.centreSymbol_ae_of_matching_physical_tubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.centreSymbol_ae_of_matching_physical_tubes
