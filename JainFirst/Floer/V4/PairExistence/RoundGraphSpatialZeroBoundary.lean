module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundarySupport
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth
import all JainFirst.NativeInterface.V2.Application

/-!
# Boundary smoothness of the completed graph-strip equation

The target chart is chosen at the actual completed boundary value.
The exact weak equation becomes a smooth Cauchy–Riemann equation
with real trace in that chart at either edge.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u)) {δ : ℝ}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "σ" => sphereProductForm D
local notation "Planes" => roundGraphSpatialPlanes G φ u T

variable (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
  (roundGraphSpatialPlanes G φ u T))

private theorem finiteDimensional_graphBraneModel (label : V2.Label) :
    FiniteDimensional ℝ (graphBranes G φ label).modelSpace := by
  cases label <;> dsimp [graphBranes] <;> infer_instance

/-- The weak equation of any completed state yields smoothness of its actual
physical map and native displacement at both physical strip edges. -/
theorem roundGraphSpatial_weak_smooth_at_boundary
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (A : Floer.StripData (I := Iₛ) (M := P) σ)
    (hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (hδ : 0 ≤ δ)
    (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w = roundGraphSpatialJetAt G φ u T w)
    (b : StripW1p δ Planes 4) (hb : b ∈ S.region)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ roundGraphSpatialPrincipal G φ u A.complexStructure (background (z.re, z.im), x))
      (fun z x ↦ -roundGraphSpatialZerothResidual G φ u A.complexStructure
        (background (z.re, z.im), x))
      (fun z ↦ S.fullBoundedValue b (z.re, z.im)))
    (side : Bool) (s : ℝ) :
    ContDiffWithinAt ℝ ∞ (S.fullBoundedValue b : Point → Fibre) closedStrip
        (s, stripBoundaryTime side) ∧
      ContMDiffWithinAt 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) closedStrip
        (s, stripBoundaryTime side) := by
  let w₀ : Point := (s, stripBoundaryTime side)
  let y₀ := stripMap (S.map b) w₀
  let label := V2.decoration (if side then Y else X)
  let B := graphBranes G φ label
  let F := B.modelSpace
  let : FiniteDimensional ℝ F := finiteDimensional_graphBraneModel G φ label
  have hbrane : y₀ ∈ B.support :=
    roundGraphSpatialTube_map_boundary_support G φ u T S hTube hδ hb side s
  obtain ⟨ψ, hsrc₀, had⟩ := exists_roundGraphBoundary_adaptedChart
    G φ A label (stripBoundaryTime side) y₀ hbrane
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
  have hweak := roundGraphSpatial_isWeakCauchyRiemannOn_boundaryChart
    G φ u T S hTube A hHeight background hJet b hb side Ω ψ (fun _ hz ↦ hz.1) hSource hWeak
  have htrace (r : ℝ) (hr : (r : ℂ) ∈ Ω) : (g r).2 = 0 := by
    have hrH : (r : ℂ) ∈ H := ⟨hr, by simp⟩
    have hrB : f r ∈ B.support := by
      change stripMap (S.map b) (stripBoundaryPoint side (r : ℂ)) ∈ B.support
      rw [stripBoundaryPoint_ofReal]
      exact roundGraphSpatialTube_map_boundary_support G φ u T S hTube hδ hb side
        (stripBoundarySign side * r)
    exact roundSpatialChart_adapted_trace ψ A (stripBoundaryTime side) had (hSource r hrH) hrB
  have hstd (r : ℝ) (hr : (r : ℂ) ∈ Ω) :
      roundSpatialBoundaryPrincipal ψ A side r (g r) =
        (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F) := by
    have hrH : (r : ℂ) ∈ H := ⟨hr, by simp⟩
    rw [roundSpatialBoundaryPrincipal, stripBoundaryPoint_ofReal]
    exact roundSpatialChartPrincipal_adapted_zero ψ A (stripBoundaryTime side) had
      (hTarget r hrH) (htrace r hr)
  have hsq : ∀ᵐ z ∂volume.restrict H,
      roundSpatialBoundaryPrincipal ψ A side z (g z) *
          roundSpatialBoundaryPrincipal ψ A side z (g z) = -1 :=
    ae_restrict_of_forall_mem (Ω.isOpen.measurableSet.inter
      (isClosed_le continuous_const Complex.continuous_im).measurableSet)
      (fun z hz ↦ roundSpatialChartPrincipal_sq ψ A _ (hTarget z hz))
  have hg : ContDiffOn ℝ ∞ g H :=
    contDiffOn_of_isWeakCauchyRiemannOn_halfPlane_prod (Ω := Ω) (W := U)
      (isOpen_univ.prod ψ.open_target)
      ((contDiffOn_roundSpatialBoundaryPrincipal ψ A side).mono inter_subset_left)
      ((contDiffOn_roundSpatialBoundaryRHS ψ A (roundGraphHeightAxes G φ X Y) side).mono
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
  have hβstrip (w : Point) (hw : w ∈ closedStrip) : β w ∈ complexClosedStrip := by
    apply stripBoundaryComplexMap_mapsTo side
    change e (e.symm w) ∈ closedStrip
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
  have hw₀ : w₀ ∈ closedStrip := by cases side <;> simp [w₀, stripBoundaryTime, closedStrip]
  have hβmap : MapsTo β (N ∩ closedStrip) H :=
    fun w hw ↦ ⟨hw.1, (hβstrip w hw.2).1⟩
  have hmap : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) (N ∩ closedStrip) :=
    (hphysical.comp hβ.contDiffOn.contMDiffOn hβmap).congr
      (fun w _ ↦ congrArg (stripMap (S.map b)) (hleft w).symm)
  have hsmooth : ContMDiffWithinAt 𝓘(ℝ, Point) Iₛ ∞ (stripMap (S.map b)) closedStrip w₀ :=
    (hmap w₀ ⟨hβmem, hw₀⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hβmem)) self_mem_nhdsWithin)
  exact ⟨roundGraphSpatialTube_fullBoundedValue_contDiffWithinAt G φ u T S hTube hb hw₀ hsmooth,
    hsmooth⟩

end JainFirst.Floer.V4

