module

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import JainFirst.Pairwise.TrineSpatialBoundaryWeakChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth
import all JainFirst.Pairwise.TrineArcLabels
import all JainFirst.NativeInterface.V2.Sobolev
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Boundary bootstrap and physical reconstruction for actual trine section zeros. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Native.StripAnalysis JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
variable {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ
    (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))

/-- Smoothness of the true physical map returns smoothness of the same
weighted-completion representative, also at the closed-strip boundary. -/
theorem trineSpatialTube_fullBoundedValue_contDiffWithinAt
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    {b : StripW1p δ planes 4} (hb : b ∈ S.region) {w : Point} (hw : w ∈ Floer.closedStrip)
    (h : ContMDiffWithinAt 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) Floer.closedStrip w) :
    ContDiffWithinAt ℝ ∞ (S.fullBoundedValue b : Point → Fibre) Floer.closedStrip w := by
  let a := trineSpatialResidualFeatureMap u.map T
  let x : Point → Fibre := S.fullBoundedValue b
  let y : Point → (Fin 3 → Vec3) := trineSpatialInclusion ∘ stripMap (S.map b)
  let q := (a w, x w)
  have hy : ContDiffWithinAt ℝ ∞ y Floer.closedStrip w :=
    ((contMDiff_trineSpatialInclusion).contMDiffAt.comp_contMDiffWithinAt w h).contDiffWithinAt
  have heq : EqOn y (fun p ↦ trineSpatialResidualAmbient u.map (a p, x p)) Floer.closedStrip := by
    intro p hp
    change trineSpatialInclusion (stripMap (S.map b) p) =
      trineSpatialResidualAmbient u.map (trineSpatialResidualFeatureMap u.map T p, x p)
    rw [trineSpatialResidualAmbient_eq_tube u T S hTube p (x p)]
    apply congrArg (trineSpatialInclusion)
    change stripMap (S.map b) p = S.tube (p, S.fullBoundedValue b p)
    rw [S.stripMap_eq_tube hb hp, S.fullBoundedValue_apply]
    exact congrArg (fun z : ClosedStripDomain ↦ S.tube (p, S.value b z))
      (Subtype.ext (closedStripValuePoint_coe hp)).symm
  have hdom := trineSpatialResidualDomain_mem_of_tube u T S hTube w (x w)
    (S.value_ball hb (closedStripValuePoint w))
  exact contDiffWithinAt_of_parametricImage (contDiff_trineSpatialResidualAmbient u.map) hw
    (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth w hw) (S.fullBoundedValue b).continuous.continuousWithinAt
    hy heq (trineSpatialResidualRead u.map q) (by
      intro v
      simpa only [fiberDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
        using trineSpatialResidualRead_apply u.map q hdom v)

/-- The weak equation of any completed state yields smoothness of its actual
physical map and native displacement at both physical strip edges. -/
theorem trineSpatial_weak_smooth_at_boundary
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hδ : 0 ≤ δ)
    (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ trineSpatialResidualPrincipal u.map D (background (z.re, z.im), x))
      (fun z x ↦ -trineSpatialResidualZeroth u.map D
        (background (z.re, z.im), x))
      (fun z ↦ S.fullBoundedValue b (z.re, z.im)))
    (side : Bool) (s : ℝ) :
    ContDiffWithinAt ℝ ∞ (S.fullBoundedValue b : Point → Fibre) Floer.closedStrip
        (s, stripBoundaryTime side) ∧
      ContMDiffWithinAt 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) Floer.closedStrip
        (s, stripBoundaryTime side) := by
  let w₀ : Point := (s, stripBoundaryTime side)
  let y₀ := stripMap (S.map b) w₀
  let B := trineArcBrane side
  let F := B.modelSpace
  let : FiniteDimensional ℝ F := inferInstanceAs (FiniteDimensional ℝ (Fin 3 → ℝ))
  have hbrane : y₀ ∈ B.support := by
    simpa only [B, trineArcBrane_support, y₀, w₀, stripBoundaryTime] using
      trineSpatialTube_map_boundary_support u T S hTube hδ hb side s
  obtain ⟨ψ, hsrc₀, had⟩ := exists_trineSpatialBoundary_adaptedChart
    D side (stripBoundaryTime side) y₀ hbrane
  let f : ℂ → P := fun z ↦ stripMap (S.map b) (stripBoundaryPoint side z)
  let g : ℂ → F × F := ψ ∘ f
  have hf : Continuous f :=
    (SpatialStripTube.continuous_stripMap (S.map b)).comp
      (contDiff_stripBoundaryPoint side).continuous
  let Ω : Opens ℂ :=
    ⟨{z | z.im < 1} ∩ f ⁻¹' ψ.source,
      (isOpen_lt Complex.continuous_im continuous_const).inter
        (ψ.open_source.preimage hf)⟩
  let H : Set ℂ := (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}
  let U : Set (ℂ × (F × F)) := univ ×ˢ ψ.target
  have hSource (z : ℂ) (hz : z ∈ H) : f z ∈ ψ.source := hz.1.2
  have hTarget (z : ℂ) (hz : z ∈ H) : g z ∈ ψ.target := ψ.map_source (hSource z hz)
  have hweak := trineSpatial_isWeakCauchyRiemannOn_boundaryChart
    u T S hTube background hJet b hb side Ω ψ (fun _ hz ↦ hz.1) hSource hWeak
  have htrace (r : ℝ) (hr : (r : ℂ) ∈ Ω) : (g r).2 = 0 := by
    have hrH : (r : ℂ) ∈ H := ⟨hr, by simp⟩
    have hrB : f r ∈ B.support := by
      change stripMap (S.map b) (stripBoundaryPoint side (r : ℂ)) ∈ B.support
      rw [stripBoundaryPoint_ofReal]
      simpa only [B, trineArcBrane_support, stripBoundaryTime] using
        trineSpatialTube_map_boundary_support u T S hTube hδ hb side
          (stripBoundarySign side * r)
    exact trineSpatialChart_adapted_trace ψ D (stripBoundaryTime side) had (hSource r hrH) hrB
  have hstd (r : ℝ) (hr : (r : ℂ) ∈ Ω) :
      trineSpatialBoundaryPrincipal ψ D side r (g r) =
        (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F) := by
    have hrH : (r : ℂ) ∈ H := ⟨hr, by simp⟩
    rw [trineSpatialBoundaryPrincipal, stripBoundaryPoint_ofReal]
    exact trineSpatialChartPrincipal_adapted_zero ψ D (stripBoundaryTime side) had
      (hTarget r hrH) (htrace r hr)
  have hsq : ∀ᵐ z ∂volume.restrict H,
      trineSpatialBoundaryPrincipal ψ D side z (g z) *
          trineSpatialBoundaryPrincipal ψ D side z (g z) = -1 :=
    ae_restrict_of_forall_mem (Ω.isOpen.measurableSet.inter
      (isClosed_le continuous_const Complex.continuous_im).measurableSet)
      (fun z hz ↦ trineSpatialChartPrincipal_sq ψ D _ (hTarget z hz))
  have hg : ContDiffOn ℝ ∞ g H :=
    contDiffOn_of_isWeakCauchyRiemannOn_halfPlane_prod (Ω := Ω) (W := U)
      (isOpen_univ.prod ψ.open_target)
      ((contDiffOn_trineSpatialBoundaryPrincipal ψ D side).mono inter_subset_left)
      ((contDiffOn_trineSpatialBoundaryRHS ψ D side).mono
        inter_subset_left)
      (fun z hz ↦ ⟨mem_univ _, hTarget z hz⟩) hsq htrace hstd hweak
  have hphysical : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ f H :=
    (ψ.symm.contMDiffOn.comp hg.contMDiffOn hTarget).congr
      (fun z hz ↦ (ψ.left_inv (hSource z hz)).symm)
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let β : Point → ℂ := stripBoundaryComplexMap side ∘ e.symm
  have hβ : ContDiff ℝ ∞ β := (contDiff_stripBoundaryComplexMap side).comp e.symm.contDiff
  have hleft (p : Point) : stripBoundaryPoint side (β p) = p := by
    change e (stripBoundaryComplexMap side (stripBoundaryComplexMap side (e.symm p))) = p
    rw [stripBoundaryComplexMap_involutive, e.apply_symm_apply]
  have hright (z : ℂ) : β (stripBoundaryPoint side z) = z := by
    change stripBoundaryComplexMap side (e.symm (e (stripBoundaryComplexMap side z))) = z
    rw [e.symm_apply_apply, stripBoundaryComplexMap_involutive]
  have hβstrip (w : Point) (hw : w ∈ Floer.closedStrip) : β w ∈ complexClosedStrip := by
    apply stripBoundaryComplexMap_mapsTo side
    change e (e.symm w) ∈ Floer.closedStrip
    simpa only [e.apply_symm_apply] using hw
  let z₀ : ℂ := (stripBoundarySign side * s : ℝ)
  have hz₀ : stripBoundaryPoint side z₀ = w₀ := by
    dsimp only [z₀, w₀]
    rw [stripBoundaryPoint_ofReal]
    cases side <;> simp [stripBoundarySign]
  have hβ₀ : β w₀ = z₀ := hz₀ ▸ hright z₀
  have hβmem : β w₀ ∈ Ω := by
    rw [hβ₀]
    refine ⟨by simp [z₀], ?_⟩
    change stripMap (S.map b) (stripBoundaryPoint side z₀) ∈ ψ.source
    rwa [hz₀]
  let N : Set Point := β ⁻¹' (Ω : Set ℂ)
  have hN : IsOpen N := Ω.isOpen.preimage hβ.continuous
  have hw₀ : w₀ ∈ Floer.closedStrip := by cases side <;> simp [w₀, stripBoundaryTime, Floer.closedStrip]
  have hβmap : MapsTo β (N ∩ Floer.closedStrip) H :=
    fun w hw ↦ ⟨hw.1, (hβstrip w hw.2).1⟩
  have hmap : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) (N ∩ Floer.closedStrip) :=
    (hphysical.comp hβ.contDiffOn.contMDiffOn hβmap).congr
      (fun w _ ↦ congrArg (stripMap (S.map b)) (hleft w).symm)
  have hsmooth : ContMDiffWithinAt 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) Floer.closedStrip w₀ :=
    (hmap w₀ ⟨hβmem, hw₀⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hβmem)) self_mem_nhdsWithin)
  exact ⟨trineSpatialTube_fullBoundedValue_contDiffWithinAt u T S hTube hb hw₀ hsmooth,
    hsmooth⟩

/-- Every zero in the completed chart region has its true smooth
representative and physical map on the entire closed strip. -/
theorem trineSpatialSection_zero_smooth_closedStrip
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hmap : S.map 0 = u.map)
    (hδ : 0 ≤ δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (trineSpatialResidualPrincipal u.map D)
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (trineSpatialResidualZeroth u.map D)
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hsection : S.spatialSection background U hU
      (trineSpatialResidualPrincipal u.map D)
      (trineSpatialResidualZeroth u.map D) hG hF b = 0) :
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → Fibre) Floer.closedStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) Floer.closedStrip := by
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  have hzero := trineSpatial_reference_zero u T S hTube hmap
    background hJet U hF hbackground
  have hWeak := S.spatialSection_zero_isWeakCauchyRiemannOn background U hU g f hG hF
    hδ hbackground hzero b hb hsection
  have hboundary := trineSpatial_weak_smooth_at_boundary u T S hTube
    hδ background hJet b hb hWeak
  have hinterior := trineSpatialSection_zero_smooth_interior u T S hTube
    hmap hδ background hJet U hU hG hF hbackground b hb hsection
  have h (w : Point) (hw : w ∈ Floer.closedStrip) :
      ContDiffWithinAt ℝ ∞ (S.fullBoundedValue b : Point → Fibre) Floer.closedStrip w ∧
        ContMDiffWithinAt 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) Floer.closedStrip w := by
    rcases w with ⟨s, t⟩
    change 0 ≤ t ∧ t ≤ 1 at hw
    rcases eq_or_lt_of_le hw.1 with h0 | h0
    · subst t
      exact hboundary false s
    rcases eq_or_lt_of_le hw.2 with h1 | h1
    · subst t
      exact hboundary true s
    have hw : (s, t) ∈ Floer.openStrip := ⟨h0, h1⟩
    have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
    exact ⟨((hinterior.1 _ hw).contDiffAt (ho.mem_nhds hw)).contDiffWithinAt,
      ((hinterior.2 _ hw).contMDiffAt (ho.mem_nhds hw)).contMDiffWithinAt⟩
  exact ⟨fun w hw ↦ (h w hw).1, fun w hw ↦ (h w hw).2⟩


end JainFirst.Pairwise.TrineAmbient
