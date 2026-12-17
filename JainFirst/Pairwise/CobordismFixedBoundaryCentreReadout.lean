module

public import JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol
public import JainFirst.Floer.StripCore

/-! At a zero of the actual ambient strip residual the moving vertical
readout contributes no term to its linearization. This applies to the
original tube even when its off-centre readout is not a product. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

/-- The horizontal ambient residual before applying the genuine inverse
vertical differential. It retains both physical coordinate derivatives. -/
def cobordismFixedBoundary_ambientZerothResidual
    (Λ : Features × E → W) (J : ℝ × W → W →L[ℝ] W)
    (b : Jets) (x : E) : W :=
  cobordismFixedBoundary_horizontal Λ (b,x) (1,0) +
    J (cobordismFixedBoundary_timedValue Λ (b,x))
      (cobordismFixedBoundary_horizontal Λ (b,x) (0,1))

/-- The center derivative of the zeroth-order coefficient uses only the
center readout. No factorization of the varying readout is assumed. -/
theorem cobordismFixedBoundary_zerothResidual_hasFDerivAt_of_ambient
    {Λ : Features × E → W} {J : ℝ × W → W →L[ℝ] W}
    {b : Jets} {D : E →L[ℝ] W}
    (hΛ : ContDiff ℝ ∞ Λ)
    (hInj : Injective (Floer.V4.fiberDerivative Λ (b.1, 0)))
    (h0 : cobordismFixedBoundary_ambientZerothResidual Λ J b 0 = 0)
    (hD : HasFDerivAt (cobordismFixedBoundary_ambientZerothResidual Λ J b) D 0) :
    HasFDerivAt (fun x : E ↦ cobordismFixedBoundary_zerothResidual Λ J (b,x))
      ((cobordismFixedBoundary_globalReadout Λ (b.1,0)).comp D) 0 := by
  -- The readout is smooth near this center since the vertical derivative is injective.
  have hd : DifferentiableAt ℝ (fun x : E ↦ cobordismFixedBoundary_globalReadout Λ (b.1,x)) 0 := by
    have hmem : (b.1, (0 : E)) ∈ cobordismFixedBoundary_readoutDomain Λ := hInj
    have hRead := (contDiffOn_cobordismFixedBoundary_globalReadout hΛ).contDiffAt
      ((isOpen_cobordismFixedBoundary_readoutDomain hΛ).mem_nhds hmem)
    exact (hRead.differentiableAt (by simp)).comp 0
      ((hasFDerivAt_const b.1 (0 : E)).prodMk (hasFDerivAt_id (0 : E))).differentiableAt
  have h := hd.hasFDerivAt.clm_apply hD
  rw [h0] at h
  have hzero : (fderiv ℝ (fun x : E ↦
      cobordismFixedBoundary_globalReadout Λ (b.1,x)) 0).flip (0 : W) = 0 := by
    ext1 v
    change (fderiv ℝ (fun x : E ↦ cobordismFixedBoundary_globalReadout Λ (b.1,x)) 0) v 0 = 0
    exact map_zero ((fderiv ℝ (fun x : E ↦
      cobordismFixedBoundary_globalReadout Λ (b.1,x)) 0) v)
  rw [hzero, add_zero] at h
  exact h

/-- If the physical compatible structure intertwines the center vertical
frame with a model endomorphism, the principal coefficient of the
original tube is exactly that endomorphism. -/
theorem cobordismFixedBoundary_principal_eq_of_ambient
    {Λ : Features × E → W} {J : ℝ × W → W →L[ℝ] W}
    {b : Jets} {K : E →L[ℝ] E}
    (hInj : Injective (Floer.V4.fiberDerivative Λ (b.1, 0)))
    (hK : ∀ v, J (cobordismFixedBoundary_timedValue Λ (b,0))
        (Floer.V4.fiberDerivative Λ (b.1,0) v) =
        Floer.V4.fiberDerivative Λ (b.1,0) (K v)) :
    cobordismFixedBoundary_principal Λ J (b,0) = K := by
  ext1 v
  change cobordismFixedBoundary_globalReadout Λ (b.1,0)
    (J (cobordismFixedBoundary_timedValue Λ (b,0))
      (Floer.V4.fiberDerivative Λ (b.1,0) v)) = K v
  rw [hK]
  exact cobordismFixedBoundary_globalReadout_left (F := Λ) (p := (b.1,0)) hInj (K v)

/-- When the ambient residual derivative lies in the actual vertical
image, the zeroth-order coefficient is its unique center-frame
coordinate derivative. -/
theorem cobordismFixedBoundary_zerothResidual_hasFDerivAt_of_vertical
    {Λ : Features × E → W} {J : ℝ × W → W →L[ℝ] W}
    {b : Jets} {L : E →L[ℝ] E}
    (hΛ : ContDiff ℝ ∞ Λ)
    (hInj : Injective (Floer.V4.fiberDerivative Λ (b.1, 0)))
    (h0 : cobordismFixedBoundary_ambientZerothResidual Λ J b 0 = 0)
    (hL : HasFDerivAt (cobordismFixedBoundary_ambientZerothResidual Λ J b)
      ((Floer.V4.fiberDerivative Λ (b.1,0)).comp L) 0) :
    HasFDerivAt (fun x : E ↦ cobordismFixedBoundary_zerothResidual Λ J (b,x)) L 0 := by
  have h := cobordismFixedBoundary_zerothResidual_hasFDerivAt_of_ambient hΛ hInj h0 hL
  have hEq : (cobordismFixedBoundary_globalReadout Λ (b.1,0)).comp
      ((Floer.V4.fiberDerivative Λ (b.1,0)).comp L) = L := by
    ext1 v
    change cobordismFixedBoundary_globalReadout Λ (b.1,0)
      (Floer.V4.fiberDerivative Λ (b.1,0) (L v)) = L v
    exact cobordismFixedBoundary_globalReadout_left (F := Λ) (p := (b.1,0)) hInj (L v)
  rwa [hEq] at h


section OriginalSection

open Floer
open Floer.V4 (fiberDerivative spatialAmbientStructure spatialAmbientStructure_apply_inclusion)
open NativeInterface.V2

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)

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

local notation "Λ" => T.smoothReadout
local notation "J" => spatialAmbientStructure i C.normalize A.complexStructure
set_option quotPrecheck false in
local notation "dV" => fun z : Point ↦ fiberDerivative T.smoothReadout ((C.background z).1,0)

/-- Symbol of the actual completed section, computed by differentiating
the physical ambient residual before reading it in the center frame.
The hypotheses use only the center frame and the physical ambient
equation. No split off-center inverse or substitute tube is required. -/
theorem centreSymbol_ae_of_ambient
    (K L : Point → E →L[ℝ] E)
    (hK : ∀ᵐ z ∂ν, ∀ v, J (cobordismFixedBoundary_timedValue Λ (C.background z,0))
        (dV z v) = dV z (K z v))
    (h0 : ∀ᵐ z ∂ν, cobordismFixedBoundary_ambientZerothResidual Λ J (C.background z) 0 = 0)
    (hL : ∀ᵐ z ∂ν, HasFDerivAt
      (cobordismFixedBoundary_ambientZerothResidual Λ J (C.background z))
      ((dV z).comp (L z)) 0) :
    ∀ᵐ z ∂ν, ∀ q : E × E × E,
      C.centreSymbol z q = q.2.1 + K z q.2.2 + L z q.1 := by
  filter_upwards [C.centreSymbol_ae, hK, h0, hL] with z hC hk hzero hl
  have hb : C.background z ∈ C.U :=
    C.background_mem (subset_closure (mem_range_self z))
  have hz : (0 : E) ∈ ball 0 C.S.radius := mem_ball_self C.S.radius_pos
  have hd := (C.coefficientDomain (show (C.background z, (0 : E)) ∈
    C.U ×ˢ ball 0 C.S.radius from ⟨hb,hz⟩)).1
  change Injective (dV z) at hd
  have hK' := cobordismFixedBoundary_principal_eq_of_ambient hd hk
  have hL' := cobordismFixedBoundary_zerothResidual_hasFDerivAt_of_vertical
    T.readout_smooth hd hzero hl
  intro q
  rw [hC, C.principal_eq, C.zerothResidual_eq, hK', hL'.fderiv]

/-- For an actual zero-H strip the unprojected center residual vanishes
in the ambient vector space itself. This is stronger than vanishing
after the inverse vertical differential has been applied. -/
theorem ambientZerothResidual_eq_zero_of_strip
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (hu : u.map = u₀)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (z : Point) (hz : z ∈ openStrip) :
    cobordismFixedBoundary_ambientZerothResidual Λ J (C.background z) 0 = 0 := by
  let ds : Point := (1,0)
  let dt : Point := (0,1)
  have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hn : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hs : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip := hu ▸ u.smooth
  let χ := cobordismFixedBoundary_physicalFeatures i u₀ F.matrix
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ F hs
  have hχd := ((hχ z hc).contDiffAt hn).differentiableAt (by simp)
  have hΛ₀ (w : Point) : Λ (χ w, 0) = i (stripMap u₀ w) := by
    have hh := (T.exact_readout (stripParameter w.1, chordParameter w.2)
      0 (mem_ball_self T.radius_pos)).symm
    rw [T.center_eq] at hh
    exact hh
  let D : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i (stripMap u₀ z)
  let du : Point →L[ℝ] E := mfderiv 𝓘(ℝ, Point) I (stripMap u₀) z
  have hD (v : Point) : cobordismFixedBoundary_horizontal Λ (C.background z, 0) v =
      D (du v) := by
    have hd := (T.readout_smooth.differentiable (by simp) (χ z, 0)).hasFDerivAt.comp z
      (hχd.hasFDerivAt.prodMk (hasFDerivAt_const (0 : E) z))
    have hphys := mfderiv_comp_apply z (i.contMDiff.mdifferentiableAt (by simp))
      (((hs z hc).contMDiffAt hn).mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at hphys
    change fderiv ℝ (i ∘ stripMap u₀) z v = D (du v) at hphys
    have hcomp : fderiv ℝ (i ∘ stripMap u₀) z =
        (fderiv ℝ Λ (χ z,0)).comp ((fderiv ℝ χ z).prod 0) := by
      rw [← show Λ ∘ (fun w : Point ↦ (χ w, (0 : E))) = i ∘ stripMap u₀ from funext hΛ₀]
      exact hd.fderiv
    rw [C.background_exact _ hc, ← hphys, hcomp]
    change fderiv ℝ Λ (χ z,0) (fderivWithin ℝ χ closedStrip z v,0) = _
    rw [fderivWithin_of_mem_nhds hn]
    rfl
  have ht : cobordismFixedBoundary_timedValue Λ (C.background z,0) =
      (z.2, i (stripMap u₀ z)) := by
    rw [C.background_exact _ hc]
    exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hc)) (hΛ₀ z)
  have hJ (v : E) : J (z.2, i (stripMap u₀ z)) (D v) =
      D (A.complexStructure.tangentEndomorphism (z.2, stripMap u₀ z) v) :=
    spatialAmbientStructure_apply_inclusion i C.normalize A.complexStructure C.O_open i.contMDiff
      C.normalize_smooth (fun x _ ↦ C.ambientInclusion (mem_range_self x)) C.normalize_left
      z.2 (stripMap u₀ z) v
  have he := u.equation z hz
  rw [stripTimeDerivative, show (fun x ↦ A.hamiltonian (z.2, x)) = fun _ ↦ 0 from
    funext (hZero z.2), SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero, hu] at he
  change cobordismFixedBoundary_horizontal Λ (C.background z,0) ds +
    J (cobordismFixedBoundary_timedValue Λ (C.background z,0))
      (cobordismFixedBoundary_horizontal Λ (C.background z,0) dt) = 0
  rw [hD, hD, ht, hJ, ← map_add]
  exact (congrArg D he).trans (map_zero D)

/-- On an actual strip the physical-zero hypothesis of the symbol
formula is automatic, on the full open strip including both tails. -/
theorem centreSymbol_ae_of_strip
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (hu : u.map = u₀)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (K L : Point → E →L[ℝ] E)
    (hK : ∀ᵐ z ∂ν, ∀ v, J (cobordismFixedBoundary_timedValue Λ (C.background z,0))
        (dV z v) = dV z (K z v))
    (hL : ∀ᵐ z ∂ν, HasFDerivAt
      (cobordismFixedBoundary_ambientZerothResidual Λ J (C.background z))
      ((dV z).comp (L z)) 0) :
    ∀ᵐ z ∂ν, ∀ q : E × E × E,
      C.centreSymbol z q = q.2.1 + K z q.2.2 + L z q.1 := by
  refine C.centreSymbol_ae_of_ambient K L hK ?_ hL
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  exact C.ambientZerothResidual_eq_zero_of_strip u hu hZero z hz


end CobordismFixedBoundarySpatialSectionData
end OriginalSection

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.cobordismFixedBoundary_zerothResidual_hasFDerivAt_of_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedBoundary_zerothResidual_hasFDerivAt_of_ambient

/-- info: 'JainFirst.Pairwise.cobordismFixedBoundary_principal_eq_of_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedBoundary_principal_eq_of_ambient

/-- info: 'JainFirst.Pairwise.cobordismFixedBoundary_zerothResidual_hasFDerivAt_of_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedBoundary_zerothResidual_hasFDerivAt_of_vertical

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.centreSymbol_ae_of_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.centreSymbol_ae_of_ambient

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.ambientZerothResidual_eq_zero_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.ambientZerothResidual_eq_zero_of_strip

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.centreSymbol_ae_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.centreSymbol_ae_of_strip
