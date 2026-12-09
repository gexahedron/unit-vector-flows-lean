module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionFrameBound
public import JainFirst.Pairwise.CobordismFixedBoundaryCertifiedSphereFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryCertifiedSphereFrame
import all JainFirst.Floer.V4.PairExistence.StripSphereTransport
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.BlockF2TraceBound

/-! Choose the exact tangent frame together with its quantitative first-jet
bound, rather than trying to certify an arbitrary existential frame later. -/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "R³" => Fin 3 → ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "rawSphere" => (fun x : UnitSphere ↦ ofLp (x : Vec3))

/-- The derivative of a globally smooth finite readout is uniformly bounded
on the compactified image of the literal center features. -/
theorem exists_nativeContinuation_comp_firstJetBound
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : C(Square, X)) (g : X → Y) (hg : ContDiff ℝ ∞ g)
    (hm : ContDiffOn ℝ ∞ (stripMap m) closedStrip) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (stripMap m) closedStrip z‖ ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (g ∘ stripMap m) closedStrip z‖ ≤ C := by
  obtain ⟨Cg, hCg⟩ := (isCompact_range m.continuous).exists_bound_of_continuousOn
    ((contDiff_infty_iff_fderiv.1 hg).2.continuous.continuousOn)
  refine ⟨max Cg 0 * B, mul_nonneg (le_max_right _ _) hB₀, fun z hz ↦ ?_⟩
  have hdm := (hm.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hdg := (hg.differentiable (by simp) (stripMap m z)).hasFDerivAt
  rw [(hdg.comp_hasFDerivWithinAt z hdm).fderivWithin (uniqueDiffOn_closedStrip z hz)]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact mul_le_mul ((hCg _ (mem_range_self (stripParameter z.1, chordParameter z.2))).trans
    (le_max_left _ _)) (hB z hz) (norm_nonneg _) (le_max_right _ _)

/-- Choose a quantifiably bounded actual ambient sphere frame along the
original compactified continuation map, allowing arbitrary chord paths. -/
theorem exists_nativeContinuation_sphereFrameBounded (u : C(Square, UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap u) closedStrip)
    {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (rawSphere ∘ stripMap u) closedStrip z‖ ≤ B) :
    ∃ F : CobordismFixedBoundaryAmbientFrame cobordismFixedBoundary_sphereInclusion u,
      ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip,
        ‖fderivWithin ℝ (stripMap F.matrix) closedStrip z‖ ≤ C := by
  obtain ⟨T, hCert⟩ := exists_sphereStripTransport_certified u hu
  obtain ⟨C, hC, hMat⟩ :=
    hCert.exists_globalFirstJetBound (raw_stripMap_contDiffOn u hu) T.smooth hB₀ hB
  let F := fixedBoundary_certFrameSphere u T
  refine ⟨F, ?_⟩
  exact exists_nativeContinuation_comp_firstJetBound T.matrix
    (fixedBoundary_readRotation (u (stripTransportMidpoint, stripTransportMidpoint)))
    (contDiff_fixedBoundary_readRotation _) T.smooth hC hMat

variable {D : Type} [Fintype D]

/-- Same exact finite-product frame, with the first derivative certified
simultaneously for all sphere components. -/
theorem exists_nativeContinuation_productSphereFrameBounded
    (u : C(Square, D → UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap u) closedStrip)
    (hB : ∀ d : D, ∃ B ≥ 0, ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun w ↦ rawSphere (stripMap u w d)) closedStrip z‖ ≤ B) :
    ∃ F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) u,
      ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip,
        ‖fderivWithin ℝ (stripMap F.matrix) closedStrip z‖ ≤ C := by
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified u hu
  have hMat (d : D) : ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (stripMap ((T.coords d).matrix)) closedStrip z‖ ≤ C := by
    obtain ⟨B, hB₀, hBd⟩ := hB d
    let ud := stripSphereCoordinate u d
    have hud : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap ud) closedStrip := by
      exact (contMDiff_apply (i := d)).comp_contMDiffOn hu
    exact (hCert d).exists_globalFirstJetBound (raw_stripMap_contDiffOn ud hud)
      (T.coords d).smooth hB₀ hBd
  choose C hC hCd using hMat
  let L (z : Point) (d : D) :=
    fderivWithin ℝ (stripMap (T.coords d).matrix) closedStrip z
  let sumC := ∑ d, C d
  have hSum : 0 ≤ sumC := Finset.sum_nonneg fun d _ ↦ hC d
  have hprod (z : Point) (hz : z ∈ closedStrip) :
      ‖fderivWithin ℝ (stripMap T.matrixMap) closedStrip z‖ ≤ sumC := by
    have hp : HasFDerivWithinAt (stripMap T.matrixMap)
        (ContinuousLinearMap.pi (L z)) closedStrip z := by
      apply hasFDerivWithinAt_pi.2
      intro d
      exact ((((T.coords d).smooth.differentiableOn (by simp)) z hz).hasFDerivWithinAt)
    rw [hp.fderivWithin (uniqueDiffOn_closedStrip z hz)]
    apply ContinuousLinearMap.opNorm_le_bound _ hSum
    intro w
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hSum (norm_nonneg _))]
    intro d
    have hd := Finset.single_le_sum (f := C) (fun d _ ↦ hC d) (Finset.mem_univ d)
    exact ((L z d).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      ((hCd d z hz).trans hd) (norm_nonneg _))
  let F := fixedBoundary_certFrameSphereProduct u T
  refine ⟨F, ?_⟩
  exact exists_nativeContinuation_comp_firstJetBound T.matrixMap
    (fixedBoundary_readProductRotation (u (stripTransportMidpoint, stripTransportMidpoint)))
    (contDiff_fixedBoundary_readProductRotation _) T.matrixMap_smooth hSum hprod


/-- Product first jets are bounded in their actual normed-space product,
with no replacement of the physical derivative. -/
theorem exists_nativeContinuation_prodMk_firstJetBound
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : C(Square, X)) (n : C(Square, Y))
    (hm : ContDiffOn ℝ ∞ (stripMap m) closedStrip) (hn : ContDiffOn ℝ ∞ (stripMap n) closedStrip)
    {B C : ℝ} (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C)
    (hB : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (stripMap m) closedStrip z‖ ≤ B)
    (hC : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (stripMap n) closedStrip z‖ ≤ C) :
    ∃ D ≥ (0 : ℝ), ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (stripMap (m.prodMk n)) closedStrip z‖ ≤ D := by
  refine ⟨max B C, hB₀.trans (le_max_left _ _), fun z hz ↦ ?_⟩
  let L := fderivWithin ℝ (stripMap m) closedStrip z
  let Q := fderivWithin ℝ (stripMap n) closedStrip z
  have hD : HasFDerivWithinAt (stripMap (m.prodMk n)) (L.prod Q) closedStrip z :=
    ((hm.differentiableOn (by simp) z hz).hasFDerivWithinAt).prodMk
      (hn.differentiableOn (by simp) z hz).hasFDerivWithinAt
  rw [hD.fderivWithin (uniqueDiffOn_closedStrip z hz)]
  apply ContinuousLinearMap.opNorm_le_bound _ (hC₀.trans (le_max_right _ _))
  intro e
  change max ‖L e‖ ‖Q e‖ ≤ max B C * ‖e‖
  exact max_le ((L.le_opNorm e).trans
    (mul_le_mul_of_nonneg_right ((hB z hz).trans (le_max_left _ _)) (norm_nonneg _)))
    ((Q.le_opNorm e).trans
      (mul_le_mul_of_nonneg_right ((hC z hz).trans (le_max_right _ _)) (norm_nonneg _)))

section ProductFrames
variable {E₀ E₁ A₀ A₁ H₀ H₁ M₀ M₁ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀]
  [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁]
  [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace M₀] [TopologicalSpace M₁]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₀.Boundaryless] [I₁.Boundaryless] [ChartedSpace H₀ M₀] [ChartedSpace H₁ M₁]
  [IsManifold I₀ ∞ M₀] [IsManifold I₁ ∞ M₁]
  {i : SmoothEmbedding I₀ 𝓘(ℝ, A₀) ∞ M₀ A₀}
  {j : SmoothEmbedding I₁ 𝓘(ℝ, A₁) ∞ M₁ A₁}
  {u : C(Square, M₀)} {v : C(Square, M₁)}

theorem CobordismFixedBoundaryAmbientFrame.prodMap_firstJetBound
    (F : CobordismFixedBoundaryAmbientFrame i u) (G : CobordismFixedBoundaryAmbientFrame j v)
    {B C : ℝ} (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C)
    (hB : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (stripMap F.matrix) closedStrip z‖ ≤ B)
    (hC : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (stripMap G.matrix) closedStrip z‖ ≤ C) :
    ∃ D ≥ (0 : ℝ), ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (stripMap (F.prodMap G).matrix) closedStrip z‖ ≤ D := by
  obtain ⟨D, hD, hBounds⟩ := exists_nativeContinuation_prodMk_firstJetBound
    F.matrix G.matrix F.matrix_smooth G.matrix_smooth hB₀ hC₀ hB hC
  let g (p : (E₀ →L[ℝ] A₀) × (E₁ →L[ℝ] A₁)) := p.1.prodMap p.2
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_clm_apply_iff.2
    intro x
    exact (contDiff_fst.clm_apply contDiff_const).prodMk (contDiff_snd.clm_apply contDiff_const)
  exact exists_nativeContinuation_comp_firstJetBound (F.matrix.prodMk G.matrix)
    g hg (F.matrix_smooth.prodMk G.matrix_smooth) hD hBounds

end ProductFrames

end JainFirst.Pairwise
