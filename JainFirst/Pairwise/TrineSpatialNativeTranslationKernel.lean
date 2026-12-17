module

public import JainFirst.Analysis.SpatialChartTranslationKernel
public import JainFirst.Pairwise.TrineSpatialNativeTranslationField
import all JainFirst.Pairwise.TrineSpatialResidualCoefficients
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Pairwise.TrineSpatialResidualIdentification
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.Strip

/-!
# The actual trine derivative annihilates physical translation

The ambient equation is exactly the physical perturbed strip equation
under the sphere-product inclusion. The differentiated ambient zero
has the same two finite coefficients as the genuine native section.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 125000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Features" => TrineSpatialFeatures
local notation "Jets" => TrineSpatialJetFeatures
local notation "Point" => (ℝ × ℝ)
local notation "ι" => trineSpatialInclusion
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, Ambient) ι
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)

/-- Pointwise, and with the literal two native jets, the spatial section
linearization annihilates the genuine longitudinal translation. -/
theorem trineSpatialNativeTranslationField_linearized_eq_zero
    {A : StripData trineProductForm} {input output : HamiltonianChord A globalTrine globalEquators}
    (u : Strip A input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
    {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (b : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, b w = trineSpatialResidualJetAt u.map T w)
    {z : Point} (hz : z ∈ openStrip) :
    let ξ := trineSpatialNativeTranslationField u T
    let g := trineSpatialResidualPrincipal u.map A
    let f := trineSpatialResidualZeroth u.map A
    fderivWithin ℝ ξ closedStrip z ds + g (b z, 0) (fderivWithin ℝ ξ closedStrip z dt) +
      fderiv ℝ (fun q : Fibre ↦ f (b z, q)) 0 (ξ z) = 0 := by
  let χ := trineSpatialResidualFeatureMap u.map T
  let Λ := trineSpatialResidualAmbient u.map
  let g := trineSpatialResidualPrincipal u.map A
  let f := trineSpatialResidualZeroth u.map A
  let ξ := trineSpatialNativeTranslationField u T
  let Φ := fun p : Point × Fibre ↦ Λ (χ p.1, p.2)
  let J := trineSpatialAmbientComplex A
  let X₀ := trineSpatialAmbientHamiltonian A
  let H := fun p : Point × Fibre ↦ trineSpatialResidualRead u.map (χ p.1, p.2)
  let centre := fun w : Point ↦ S.tube (w, 0)
  have hχs := contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth
  have hΛ : ContDiff ℝ ∞ Λ := contDiff_trineSpatialResidualAmbient u.map
  have hχ (w : Point) (hw : w ∈ openStrip) : ContDiffAt ℝ ∞ χ w :=
    (hχs w (Ioo_subset_Icc_self hw)).contDiffAt (stripClosed_mem_nhds hw)
  have hs : ContDiffAt ℝ 2 Φ (z, 0) :=
    (hΛ.contDiffAt.comp (z, 0)
      (((hχ z hz).comp (z, 0) contDiffAt_fst).prodMk contDiffAt_snd)).of_le (by simp)
  have hξC := contDiffOn_trineSpatialNativeTranslationField u T z (Ioo_subset_Icc_self hz)
  have hξ : DifferentiableAt ℝ ξ z :=
    (hξC.contDiffAt (stripClosed_mem_nhds hz)).differentiableAt (by simp)
  have hC (w : Point) : Φ (w, 0) = ι (centre w) :=
    trineSpatialResidualAmbient_eq_tube u T S hTube w 0
  have hCentre : centre = stripMap u.map :=
    funext (trineSpatialTube_centre u T S hTube)
  have hP (w : Point) : (χ w, (0 : Fibre)) ∈ trineSpatialResidualDomain u.map :=
    trineSpatialCentre_mem_residualDomain u T w
  have hJ : DifferentiableAt ℝ J (z.2, Φ (z, 0)) := by
    let U := (univ : Set ℝ) ×ˢ sphereProductAmbientOpen (Fin 3)
    have hU : IsOpen U := isOpen_univ.prod (sphereProductAmbientOpen (Fin 3)).isOpen
    have hmem : (z.2, Φ (z, 0)) ∈ U :=
      ⟨mem_univ _, (hP z).2⟩
    exact ((contDiffOn_trineSpatialAmbientComplex A _ hmem).contDiffAt
      (hU.mem_nhds hmem)).differentiableAt (by simp)
  have hX : DifferentiableAt ℝ X₀ (z.2, Φ (z, 0)) := by
    let U := (univ : Set ℝ) ×ˢ sphereProductAmbientOpen (Fin 3)
    have hU : IsOpen U := isOpen_univ.prod (sphereProductAmbientOpen (Fin 3)).isOpen
    have hmem : (z.2, Φ (z, 0)) ∈ U := ⟨mem_univ _, (hP z).2⟩
    exact ((contDiffOn_trineSpatialAmbientHamiltonian A _ hmem).contDiffAt
      (hU.mem_nhds hmem)).differentiableAt (by simp)
  have hH : DifferentiableAt ℝ (fun q ↦ H (z, q)) 0 := by
    have hOpen := isOpen_trineSpatialResidualDomain u.map
    have hRead := ((contDiffOn_trineSpatialResidualRead u.map) (χ z, 0) (hP z)).contDiffAt
      (hOpen.mem_nhds (hP z))
    exact (hRead.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hVertical (w : Point) (q : Fibre) :
      chartFibreFDeriv Φ w q = fiberDerivative Λ (χ w, q) :=
    chartFibreFDeriv_eq_comp_inr (hΛ.differentiable (by simp) (χ w, q))
  have hBase (w : Point) (hw : w ∈ openStrip) (q : Fibre) (e : Point) :
      chartBaseFDeriv Φ w q e =
        trineSpatialResidualHorizontal u.map (χ w, q) (fderivWithin ℝ χ closedStrip w e) := by
    have hD := (hχ w hw).differentiableAt (by simp)
    have hi := hD.hasFDerivAt.prodMk (hasFDerivAt_const q w)
    have hΦ : fderiv ℝ (Λ ∘ fun p : Point ↦ (χ p, q)) w =
        (fderiv ℝ Λ (χ w, q)).comp ((fderiv ℝ χ w).prod 0) :=
      ((hΛ.differentiable (by simp) (χ w, q)).hasFDerivAt.comp w hi).fderiv
    change fderiv ℝ (Λ ∘ fun p : Point ↦ (χ p, q)) w e = _
    rw [hΦ, fderivWithin_of_mem_nhds (stripClosed_mem_nhds hw)]
    rfl
  have hBaseT (w : Point) (hw : w ∈ openStrip) (e : Point) :
      chartBaseFDeriv Φ w 0 e =
        dι (centre w) (mfderiv 𝓘(ℝ, Point) Iₛ centre w e) :=
    (hBase w hw 0 e).trans (trineSpatialResidualHorizontal_eq_tube u T S hTube w hw 0
      (mem_ball_self S.radius_pos) e)
  have hInv : LeftInverse (H (z, 0)) (chartFibreFDeriv Φ z 0) := by
    intro a
    rw [hVertical]
    exact trineSpatialResidualRead_apply u.map _ (hP z) a
  have hVel : ∀ᶠ w in 𝓝 z, chartFibreFDeriv Φ w 0 (ξ w) = chartBaseFDeriv Φ w 0 ds := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz] with w hw
    have hPhys : (fun y : Point ↦ Φ (y, 0)) = ι ∘ stripMap u.map := by
      funext y
      exact (hC y).trans (congrArg ι (congrFun hCentre y))
    let e := S.tube_frame w 0 (mem_ball_self S.radius_pos)
    let d := mfderiv 𝓘(ℝ, Point) Iₛ centre w ds
    have hξ' : ξ w = e d := by
      change H (w, 0) (fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip w ds) = _
      rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hw), ← hPhys]
      change H (w, 0) (chartBaseFDeriv Φ w 0 ds) = _
      rw [hBaseT w hw ds]
      exact trineSpatialResidualRead_eq_tube u T S hTube w 0 (mem_ball_self S.radius_pos) (hP w) d
    rw [hξ', hVertical, trineSpatialResidualVertical_eq_tube u T S hTube w 0
      (mem_ball_self S.radius_pos), hBaseT w hw ds]
    exact congrArg (dι (centre w)) (e.symm_apply_apply d)
  have hSolution : ∀ᶠ w in 𝓝 z, spatialChartPerturbedCRResidual Φ
      (fun w x ↦ J (w.2, x)) (fun w x ↦ X₀ (w.2, x)) ds dt w 0 = 0 := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz] with w hw
    have hXw : X₀ (w.2, Φ (w, 0)) =
        dι (centre w) (chordVectorField A w.2 (centre w)) := by
      rw [hC]
      exact trineSpatialAmbientHamiltonian_inclusion A w.2 (centre w)
    have hJw (a : Fibre) : J (w.2, Φ (w, 0)) (dι (centre w) a) =
        dι (centre w) (A.complexStructure.tangentEndomorphism (w.2, centre w) a) := by
      rw [hC]
      exact trineSpatialAmbientComplex_inclusion A w.2 (centre w) a
    have hEq :
        (mfderiv 𝓘(ℝ, Point) Iₛ centre w ds : Fibre) +
          A.complexStructure.tangentEndomorphism (w.2, centre w)
            ((mfderiv 𝓘(ℝ, Point) Iₛ centre w dt : Fibre) - chordVectorField A w.2 (centre w)) = 0 := by
      rw [hCentre]
      exact u.equation w hw
    change chartBaseFDeriv Φ w 0 ds + J (w.2, Φ (w, 0))
      (chartBaseFDeriv Φ w 0 dt - X₀ (w.2, Φ (w, 0))) = 0
    rw [hBaseT w hw ds, hBaseT w hw dt, hXw]
    let D₀ : Fibre →L[ℝ] Ambient := dι (centre w)
    let a : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ centre w ds
    let c : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ centre w dt
    let x₀ : Fibre := chordVectorField A w.2 (centre w)
    let Ja : Fibre := A.complexStructure.tangentEndomorphism (w.2, centre w) (c - x₀)
    change D₀ a + J (w.2, Φ (w, 0)) (D₀ c - D₀ x₀) = 0
    have hJ' : J (w.2, Φ (w, 0)) (D₀ (c - x₀)) = D₀ Ja := hJw (c - x₀)
    have hE : a + Ja = 0 := hEq
    rw [← map_sub D₀ c x₀, hJ', ← map_add, hE, map_zero]
  have hZero := spatialChartPerturbedCR_translation_eq_zero hs hJ hX hH hξ hInv hVel hSolution
  have htime := trineSpatialResidualFeatureMap_time u.map T (Ioo_subset_Icc_self hz)
  have hJp : g (b z, 0) = (H (z, 0)).comp ((J (z.2, Φ (z, 0))).comp (chartFibreFDeriv Φ z 0)) := by
    rw [hJet z (Ioo_subset_Icc_self hz), hVertical]
    change (H (z, 0)).comp ((J ((χ z).1, Φ (z, 0))).comp (fiberDerivative Λ (χ z, 0))) = _
    rw [htime]
  have hFp : (fun q : Fibre ↦ f (b z, q)) = fun q ↦ H (z, q) (spatialChartPerturbedCRResidual Φ
      (fun w x ↦ J (w.2, x)) (fun w x ↦ X₀ (w.2, x)) ds dt z q) := by
    funext q
    rw [hJet z (Ioo_subset_Icc_self hz)]
    change H (z, q) (trineSpatialResidualHorizontal u.map (χ z, q)
      (fderivWithin ℝ χ closedStrip z ds) + J ((χ z).1, Φ (z, q))
        (trineSpatialResidualHorizontal u.map (χ z, q) (fderivWithin ℝ χ closedStrip z dt) -
          X₀ ((χ z).1, Φ (z, q)))) = _
    rw [htime, ← hBase z hz q ds, ← hBase z hz q dt]
    rfl
  change fderivWithin ℝ ξ closedStrip z ds + g (b z, 0) (fderivWithin ℝ ξ closedStrip z dt) +
    fderiv ℝ (fun q : Fibre ↦ f (b z, q)) 0 (ξ z) = 0
  rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz), hJp, hFp]
  exact hZero

end JainFirst.Pairwise.TrineAmbient
