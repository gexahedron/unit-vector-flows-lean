module

public import JainFirst.Pairwise.NativeCylindricalZeroGeometry
public import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialCoefficients
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Native.BlockF2ClosedCore

/-!
# The cylindrical completed coefficients are the original physical equation

All comparisons use the existing spatial section and its original tube
frame.  The common local radius supplies both retained geometric readouts;
no alternate nonlinear section, coordinate field or native solution is
postulated.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalZero

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance zeroCoefficientsExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output) (F : CobordismFixedBoundaryAmbientFrame i u.map)
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

local notation "Features" => CobordismFixedBoundaryFeatures E W
local notation "Jets" => CobordismFixedBoundarySpatialJets E W
local notation "χ" => cobordismFixedBoundary_physicalFeatures i u.map F.matrix
local notation "Λ" => T.smoothReadout
local notation "J" => spatialAmbientStructure i C.normalize A.complexStructure
local notation "dι" => mfderiv I 𝓘(ℝ, W) i

include u F in
theorem valueFeature_eq (w : Point) (hw : w ∈ closedStrip) (x : E) :
    cobordismFixedBoundary_valueFeature (C.background w,x) = (χ w,x) := by
  rw [cobordismFixedBoundary_valueFeature, C.background_exact w hw]
  rfl

include u F in
theorem timedValue_eq (w : Point) (hw : w ∈ closedStrip)
    (x : E) (hx : x ∈ ball (0 : E) T.radius) :
    cobordismFixedBoundary_timedValue Λ (C.background w,x) =
      (w.2,i (C.S.tube (w,x))) := by
  change ((C.background w).1.1, Λ (cobordismFixedBoundary_valueFeature (C.background w,x))) = _
  rw [valueFeature_eq u F C w hw x, readout_eq_tube u F C w x hx,
    C.background_exact w hw]
  exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hw)) rfl

include u F in
/-- The literal finite vertical derivative is the original spatial
frame inverse, followed by the actual ambient inclusion derivative. -/
theorem vertical_eq_tube (w : Point) (x : E)
    (hxS : x ∈ ball (0 : E) C.S.radius) (hxT : x ∈ ball (0 : E) T.radius) (v : E) :
    fiberDerivative Λ (χ w,x) v = dι (C.S.tube (w,x)) ((C.S.tube_frame w x hxS).symm v) := by
  let g : E → M := fun a ↦ C.S.tube (w,a)
  have hg : MDifferentiableAt 𝓘(ℝ, E) I g x := by
    have h := ((T.fiber_smooth (stripParameter w.1,chordParameter w.2) x hxT).contMDiffAt
      (isOpen_ball.mem_nhds hxT)).mdifferentiableAt (by simp)
    simpa only [g, tube_eq u F C] using h
  have he : (fun a : E ↦ Λ (χ w,a)) =ᶠ[𝓝 x] i ∘ g := by
    filter_upwards [isOpen_ball.mem_nhds hxT] with a ha
    exact readout_eq_tube u F C w a ha
  have hf := hasFDerivAt_fiberDerivative Λ
    (T.readout_smooth.differentiable (by simp) (χ w,x))
  have hm := mfderiv_comp_apply x (i.contMDiff.mdifferentiableAt (by simp)) hg v
  rw [mfderiv_eq_fderiv] at hm
  have hFrame : mfderiv 𝓘(ℝ, E) I g x v = (C.S.tube_frame w x hxS).symm v :=
    (C.S.tube_frame_symm w x hxS v).symm
  rw [hFrame] at hm
  exact (DFunLike.congr_fun hf.fderiv.symm v).trans
    ((DFunLike.congr_fun he.fderiv_eq v).trans hm)

include u F in
/-- The geometric left inverse reads precisely the retained native
frame, on every tangent vector at the same displaced point. -/
theorem read_eq_tube (w : Point) (x : E)
    (hxS : x ∈ ball (0 : E) C.S.radius) (hxT : x ∈ ball (0 : E) T.radius)
    (v : TangentSpace I (C.S.tube (w,x))) :
    cobordismFixedBoundary_globalReadout Λ (χ w,x) (dι (C.S.tube (w,x)) v) =
      C.S.tube_frame w x hxS v := by
  let e := C.S.tube_frame w x hxS
  have h := vertical_eq_tube u F C w x hxS hxT (e v)
  change _ = dι (C.S.tube (w,x)) (e.symm (e v)) at h
  rw [e.symm_apply_apply] at h
  rw [← h]
  exact cobordismFixedBoundary_globalReadout_left (T.readout_deriv_injective _ x hxT) (e v)

include u F in
/-- The feature derivative holding the coordinate fixed is exactly the
horizontal derivative of the same original physical tube. -/
theorem horizontal_eq_tube (w : Point) (hw : w ∈ openStrip) (x : E)
    (hxS : x ∈ ball (0 : E) C.S.radius) (hxT : x ∈ ball (0 : E) T.radius) (a : Point) :
    cobordismFixedBoundary_horizontal Λ (C.background w,x) a =
      dι (C.S.tube (w,x)) (mfderiv 𝓘(ℝ, Point) I (fun z ↦ C.S.tube (z,x)) w a) := by
  have hClosed : w ∈ closedStrip := Ioo_subset_Icc_self hw
  have hNear := stripClosed_mem_nhds hw
  have hχ : DifferentiableAt ℝ χ w :=
    ((contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
      w hClosed).contDiffAt hNear).differentiableAt (by simp)
  let g : Point → M := fun z ↦ C.S.tube (z,x)
  have hTube : MDifferentiableAt 𝓘(ℝ, Point × E) I C.S.tube (w,x) :=
    (C.S.tube_smooth.mdifferentiableOn (by simp) _ ⟨hClosed,hxS⟩).mdifferentiableAt
      (prod_mem_nhds hNear (isOpen_ball.mem_nhds hxS))
  have hWx : HasFDerivAt (fun z : Point ↦ (z,x)) (ContinuousLinearMap.inl ℝ Point E) w :=
    (hasFDerivAt_id w).prodMk (hasFDerivAt_const x w)
  have hg : MDifferentiableAt 𝓘(ℝ, Point) I g w :=
    hTube.comp w hWx.differentiableAt.mdifferentiableAt
  have he : Λ ∘ (fun z : Point ↦ (χ z,x)) = i ∘ g :=
    funext fun z ↦ readout_eq_tube u F C z x hxT
  have hcomp := (T.readout_smooth.differentiable (by simp) (χ w,x)).hasFDerivAt.comp w
    (hχ.hasFDerivAt.prodMk (hasFDerivAt_const x w))
  have hman := ((i.contMDiff.mdifferentiableAt (by simp) (x := g w)).hasMFDerivAt.comp w
    hg.hasMFDerivAt).hasFDerivAt
  rw [he] at hcomp
  rw [cobordismFixedBoundary_horizontal, valueFeature_eq u F C w hClosed x,
    C.background_exact w hClosed]
  change fderiv ℝ Λ (χ w,x) (fderivWithin ℝ χ closedStrip w a,0) = _
  rw [fderivWithin_of_mem_nhds hNear]
  exact DFunLike.congr_fun (hcomp.unique hman) a

include u F in
private theorem complex_eq_tube (w : Point) (x : E) (v : TangentSpace I (C.S.tube (w,x))) :
    J (w.2,i (C.S.tube (w,x))) (dι (C.S.tube (w,x)) v) =
      dι (C.S.tube (w,x)) (A.complexStructure.tangentEndomorphism (w.2,C.S.tube (w,x)) v) :=
  spatialAmbientStructure_apply_inclusion i C.normalize A.complexStructure
    C.O_open i.contMDiff C.normalize_smooth
    (fun y _ ↦ C.ambientInclusion (mem_range_self y)) C.normalize_left w.2 _ v

include u F in
theorem principal_eq_pair (w : Point) (hw : w ∈ closedStrip)
    (x : E) (hx : x ∈ ball (0 : E) (radius C)) :
    C.principal (C.background w,x) = C.S.pairPrincipalInFrame A w x := by
  have hxS := ball_subset_ball (radius_le_spatial C) hx
  have hxT := ball_subset_ball (radius_le_geometric C) hx
  rw [C.principal_eq]
  simp only [cobordismFixedBoundary_principal, valueFeature_eq u F C w hw x,
    timedValue_eq u F C w hw x hxT, SpatialStripTube.pairPrincipalInFrame, dite_eq_left hxS]
  apply ContinuousLinearMap.ext
  intro v
  change cobordismFixedBoundary_globalReadout Λ (χ w,x)
    (J (w.2,i (C.S.tube (w,x))) (fiberDerivative Λ (χ w,x) v)) = _
  rw [vertical_eq_tube u F C w x hxS hxT, complex_eq_tube u F C,
    read_eq_tube u F C w x hxS hxT]
  rfl

include u F in
theorem residual_eq_pair (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (w : Point) (hw : w ∈ openStrip) (x : E) (hx : x ∈ ball (0 : E) (radius C)) :
    C.zerothResidual (C.background w,x) = C.S.pairZerothResidualInFrame A w x := by
  have hxS := ball_subset_ball (radius_le_spatial C) hx
  have hxT := ball_subset_ball (radius_le_geometric C) hx
  rw [C.zerothResidual_eq]
  simp only [cobordismFixedBoundary_zerothResidual, valueFeature_eq u F C w (Ioo_subset_Icc_self hw) x,
    timedValue_eq u F C w (Ioo_subset_Icc_self hw) x hxT,
    SpatialStripTube.pairZerothResidualInFrame, dite_eq_left hxS]
  rw [show (fun y ↦ A.hamiltonian (w.2,y)) = fun _ ↦ 0 from funext (hZero w.2),
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    horizontal_eq_tube u F C w hw x hxS hxT (1,0),
    horizontal_eq_tube u F C w hw x hxS hxT (0,1), complex_eq_tube u F C]
  let vs : TangentSpace I (C.S.tube (w,x)) :=
    mfderiv 𝓘(ℝ, Point) I (fun z ↦ C.S.tube (z,x)) w (1,0)
  let vt : TangentSpace I (C.S.tube (w,x)) :=
    A.complexStructure.tangentEndomorphism (w.2,C.S.tube (w,x))
      (mfderiv 𝓘(ℝ, Point) I (fun z ↦ C.S.tube (z,x)) w (0,1))
  exact (congrArg (cobordismFixedBoundary_globalReadout Λ (χ w,x))
    ((dι (C.S.tube (w,x))).map_add vs vt).symm).trans
      (read_eq_tube u F C w x hxS hxT (vs + vt))

include u F in
/-- Both completed coefficients agree with the literal original physical
equation at every point of the same retained local fibre ball. -/
theorem coefficients (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (w : Point) (hw : w ∈ openStrip) (x : E) (hx : x ∈ ball (0 : E) (radius C)) :
    C.principal (C.background w,x) = C.S.pairPrincipalInFrame A w x ∧
      C.zerothResidual (C.background w,x) = C.S.pairZerothResidualInFrame A w x :=
  ⟨principal_eq_pair u F C w (Ioo_subset_Icc_self hw) x hx,
    residual_eq_pair u F C hZero w hw x hx⟩

end JainFirst.Pairwise.NativeCylindricalZero
