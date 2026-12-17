module

public import JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryCoordinateEquation
public import JainFirst.Floer.V4.PairExistence.SpatialStripBoundarySource
public import JainFirst.Floer.V4.PairExistence.SpatialWeakBoundaryChain
public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakCR
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.NativeInterface.V2.Sobolev

/-!
# Weak coordinates in a genuine adapted target chart

The completed displacement is composed with the actual geometric tube and
target chart. The local weak graph chain rule uses the two genuine
Hamiltonian directions, with the exact sign of upper-edge precomposition.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer
open JainFirst.Native.Slice.Block (continuous_stripParameter)
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)
open JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [MetricSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable (S : SpatialStripTube I (M := M) δ planes)

theorem continuous_stripMap (u : C(ChordInterval × ChordInterval, M)) :
    Continuous (stripMap u) :=
  u.continuous.comp ((Floer.continuous_stripParameter.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))

/-- The compactified tube controls ordinary continuity wherever the fibre
coordinate belongs to its ball, including transverse neighbourhoods of the edges. -/
theorem continuousOn_tube_ball :
    ContinuousOn S.tube ((univ : Set Point) ×ˢ ball (0 : E) S.radius) := by
  let f : Point × E → (ChordInterval × ChordInterval) × E :=
    fun q ↦ ((stripParameter q.1.1, chordParameter q.1.2), q.2)
  have hf : Continuous f :=
    (((Floer.continuous_stripParameter.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_projIcc.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
  have hm : MapsTo f ((univ : Set Point) ×ˢ ball (0 : E) S.radius)
      (univ ×ˢ ball (0 : E) S.radius) := fun _ h ↦ ⟨mem_univ _, h.2⟩
  exact (S.compactTube_continuous.comp hf.continuousOn hm).congr
    (fun w _ ↦ (S.compactTube_pullback w.1 w.2).symm)

/-- On the closed strip the full continuous coordinate reader gives the
actual physical map by the actual tube. -/
theorem stripMap_eq_tube_fullBoundedValue
    {b : StripW1p δ planes 4} (hb : b ∈ S.region) {w : Point} (hw : w ∈ closedStrip) :
    stripMap (S.map b) w = S.tube (w, S.fullBoundedValue b w) := by
  rw [S.stripMap_eq_tube hb hw, S.fullBoundedValue_apply]
  exact congrArg (fun z : ClosedStripDomain ↦ S.tube (w, S.value b z))
    (Subtype.ext (closedStripValuePoint_coe hw)).symm

private theorem fderiv_targetChart_tube_boundaryPoint {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞)
    (side : Bool) (z : ℂ) (hw : stripBoundaryPoint side z ∈ openStrip) (x : E)
    (hx : x ∈ ball 0 S.radius) (hy : S.tube (stripBoundaryPoint side z, x) ∈ ψ.source)
    (v : ℂ) (a : E) :
    fderiv ℝ (fun w : ℂ × E ↦ ψ (S.tube (stripBoundaryPoint side w.1, w.2))) (z, x) (v, a) =
      fderiv ℝ (ψ ∘ S.tube) (stripBoundaryPoint side z, x)
        (stripBoundarySign side • (v.re, v.im), a) := by
  let w := stripBoundaryPoint side z
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let q : ℂ × E → Point × E := fun r ↦ (stripBoundaryPoint side r.1, r.2)
  have htube : MDifferentiableAt 𝓘(ℝ, Point × E) I S.tube (w, x) :=
    (S.tube_smooth.mdifferentiableOn (by simp) _ ⟨Ioo_subset_Icc_self hw, hx⟩).mdifferentiableAt
      (prod_mem_nhds (stripClosed_mem_nhds hw) (isOpen_ball.mem_nhds hx))
  have hbase : DifferentiableAt ℝ (ψ ∘ S.tube) (w, x) :=
    ((ψ.mdifferentiableAt (by simp) hy).hasMFDerivAt.comp (w, x)
      htube.hasMFDerivAt).hasFDerivAt.differentiableAt
  have hα : HasFDerivAt (stripBoundaryPoint side) (stripBoundarySign side • e.toContinuousLinearMap)
      ((ContinuousLinearMap.fst ℝ ℂ E) (z, x)) := hasFDerivAt_stripBoundaryPoint side z
  have hfst : HasFDerivAt (fun r : ℂ × E ↦ r.1) (ContinuousLinearMap.fst ℝ ℂ E) (z, x) :=
    (ContinuousLinearMap.fst ℝ ℂ E).hasFDerivAt
  have hdq : HasFDerivAt q
      (((stripBoundarySign side • e.toContinuousLinearMap).comp
          (ContinuousLinearMap.fst ℝ ℂ E)).prod (ContinuousLinearMap.snd ℝ ℂ E)) (z, x) :=
    (hα.comp (z, x) hfst).prodMk (ContinuousLinearMap.snd ℝ ℂ E).hasFDerivAt
  exact DFunLike.congr_fun (hbase.hasFDerivAt.comp (z, x) hdq).fderiv (v, a)

end JainFirst.NativeInterface.V2.SpatialStripTube

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

section Coefficients

variable {D W : Type} [Fintype D] [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Chart" =>
  PartialDiffeomorph (sphereProductModel D) 𝓘(ℝ, W) (D → UnitSphere) W ∞
local notation "Pair" => StripData (I := sphereProductModel D) (sphereProductForm D)

/-- The true compatible matrix in the target chart at the physical time. -/
@[expose] def roundSpatialBoundaryPrincipal (ψ : Chart) (A : Pair) (side : Bool)
    (z : ℂ) (v : W) : W →L[ℝ] W :=
  roundSpatialChartPrincipal ψ A ((stripBoundaryPoint side z).2, v)

/-- The actual height right-hand side after the affine change of source. -/
@[expose] def roundSpatialBoundaryRHS (ψ : Chart) (A : Pair) (a : D → Vec3) (side : Bool)
    (z : ℂ) (v : W) : W :=
  stripBoundarySign side •
    roundSpatialBoundaryPrincipal ψ A side z v (roundSpatialChartHeightField ψ a v)

theorem contDiffOn_roundSpatialBoundaryPrincipal (ψ : Chart) (A : Pair) (side : Bool) :
    ContDiffOn ℝ ∞ (fun q : ℂ × W ↦ roundSpatialBoundaryPrincipal ψ A side q.1 q.2)
      (univ ×ˢ ψ.target) :=
  (contDiffOn_roundSpatialChartPrincipal ψ A).comp
    (((contDiff_snd.comp ((contDiff_stripBoundaryPoint side).comp contDiff_fst)).prodMk
      contDiff_snd).contDiffOn) (fun _ h ↦ ⟨mem_univ _, h.2⟩)

theorem contDiffOn_roundSpatialBoundaryRHS (ψ : Chart) (A : Pair) (a : D → Vec3) (side : Bool) :
    ContDiffOn ℝ ∞ (fun q : ℂ × W ↦ roundSpatialBoundaryRHS ψ A a side q.1 q.2)
      (univ ×ˢ ψ.target) := by
  let q : ℂ × W → ℝ × W := fun z ↦ ((stripBoundaryPoint side z.1).2, z.2)
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_snd.comp ((contDiff_stripBoundaryPoint side).comp contDiff_fst)).prodMk contDiff_snd
  have hm : MapsTo q ((univ : Set ℂ) ×ˢ ψ.target) (univ ×ˢ ψ.target) :=
    fun _ h ↦ ⟨mem_univ _, h.2⟩
  exact contDiffOn_const.smul
    ((contDiffOn_roundSpatialChartHamiltonianRHS ψ A a).comp hq.contDiffOn hm)

end Coefficients

section WeakChart

variable {V E W : Type} [Fintype V] [Fintype E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u)) {δ : ℝ}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "σ" => sphereProductForm D
local notation "Planes" => roundGraphSpatialPlanes G φ u T

variable (S : JainFirst.NativeInterface.V2.SpatialStripTube
  (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ (roundGraphSpatialPlanes G φ u T))
variable (hTube : SpatialStripTube.compactTube S = roundGraphSpatialCompactTube G φ u T)

include hTube in
/-- The exact local weak equation in any chosen target chart whose source
contains the actual image over the half-domain. The same theorem handles
the lower and upper edges, with the physical time and source sign retained. -/
theorem roundGraphSpatial_isWeakCauchyRiemannOn_boundaryChart
    (A : Floer.StripData (I := Iₛ) (M := P) σ)
    (hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w = roundGraphSpatialJetAt G φ u T w)
    (b : StripW1p δ Planes 4) (hb : b ∈ S.region) (side : Bool) (Ω : Opens ℂ)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞)
    (hΩ : (Ω : Set ℂ) ⊆ {z : ℂ | z.im < 1})
    (hSource : ∀ z ∈ (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im},
      stripMap (S.map b) (stripBoundaryPoint side z) ∈ ψ.source)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ roundGraphSpatialPrincipal G φ u A.complexStructure (background (z.re, z.im), x))
      (fun z x ↦ -roundGraphSpatialZerothResidual G φ u A.complexStructure
        (background (z.re, z.im), x))
      (fun z ↦ S.fullBoundedValue b (z.re, z.im))) :
    IsWeakCauchyRiemannOn 4 ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im})
      (roundSpatialBoundaryPrincipal ψ A side)
      (roundSpatialBoundaryRHS ψ A (roundGraphHeightAxes G φ X Y) side)
      (fun z ↦ ψ (stripMap (S.map b) (stripBoundaryPoint side z))) := by
  let H : Set ℂ := (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}
  let α := stripBoundaryPoint side
  let k := stripBoundarySign side
  let ξ : ℂ → Fibre := fun z ↦ S.fullBoundedValue b (α z)
  let q : ℂ × Fibre → Point × Fibre := fun w ↦ (α w.1, w.2)
  let g : ℂ × Fibre → W := fun w ↦ ψ (S.tube (q w))
  let U : Set (ℂ × Fibre) := {z : ℂ | z.im < 1} ×ˢ ball 0 S.radius
  let O : Set (ℂ × Fibre) := U ∩ (S.tube ∘ q) ⁻¹' ψ.source
  let Oplus : Set (ℂ × Fibre) := O ∩ {w | 0 ≤ w.1.im}
  have hqc : ContDiff ℝ ∞ q :=
    ((contDiff_stripBoundaryPoint side).comp contDiff_fst).prodMk contDiff_snd
  have hU : IsOpen U := (isOpen_lt Complex.continuous_im continuous_const).prod isOpen_ball
  have hUq : MapsTo q U ((univ : Set Point) ×ˢ ball (0 : Fibre) S.radius) :=
    fun _ hw ↦ ⟨mem_univ _, hw.2⟩
  have hO : IsOpen O :=
    (S.continuousOn_tube_ball.comp hqc.continuous.continuousOn hUq).isOpen_inter_preimage
      hU ψ.open_source
  have hOq : MapsTo q Oplus (closedStrip ×ˢ ball (0 : Fibre) S.radius) := by
    intro w hw
    have ht₁ : w.1.im < 1 := hw.1.1.1
    exact ⟨stripBoundaryPoint_closed side w.1 hw.2 ht₁.le, hw.1.1.2⟩
  have hSourceq : MapsTo (S.tube ∘ q) Oplus ψ.source := fun _ hw ↦ hw.1.2
  have hg : ContDiffOn ℝ ∞ g Oplus :=
    (ψ.contMDiffOn.comp (S.tube_smooth.comp hqc.contDiffOn.contMDiffOn hOq) hSourceq).contDiffOn
  have hwclosed (z : ℂ) (hz : z ∈ H) : α z ∈ closedStrip :=
    stripBoundaryPoint_closed side z hz.2 (hΩ hz.1).le
  have hx (z : ℂ) : ξ z ∈ ball 0 S.radius := by
    change S.fullBoundedValue b (α z) ∈ _
    rw [S.fullBoundedValue_apply]
    exact S.value_ball hb (closedStripValuePoint (α z))
  have hsame (z : ℂ) (hz : z ∈ H) : stripMap (S.map b) (α z) = S.tube (α z, ξ z) :=
    S.stripMap_eq_tube_fullBoundedValue hb (hwclosed z hz)
  have hy (z : ℂ) (hz : z ∈ H) : S.tube (α z, ξ z) ∈ ψ.source :=
    hsame z hz ▸ hSource z hz
  have hgraph : ∀ z ∈ H, (z, ξ z) ∈ O :=
    fun z hz ↦ ⟨⟨hΩ hz.1, hx z⟩, hy z hz⟩
  have hsub : H ⊆ complexClosedStrip := fun z hz ↦ ⟨hz.2, (hΩ hz.1).le⟩
  have h := (isWeakCauchyRiemannOn_stripBoundaryMap side hWeak).mono hsub
  have hPush := isWeakCauchyRiemannOn_comp_graph_halfPlane
    (Ω := Ω) (p := 4) (g := g) (W := O)
    (J' := roundSpatialBoundaryPrincipal ψ A side)
    (η' := roundSpatialBoundaryRHS ψ A (roundGraphHeightAxes G φ X Y) side)
    (by norm_num) h hO (hg.of_le (by simp)) hgraph
  refine (hPush ?_).congr ?_
  · intro z hz a c hEq
    have hzH : z ∈ H := interior_subset hz
    have hzim : 0 < z.im := ((interior_inter_setOf_im_nonneg Ω.isOpen).subset hz).2
    let w := α z
    let x := ξ z
    have hw : w ∈ openStrip := stripBoundaryPoint_open side z hzim (hΩ hzH.1)
    have hd₁ : fderiv ℝ g (z, x) (1, a) =
        fderiv ℝ (ψ ∘ S.tube) (w, x) (k • ((1, 0) : Point), a) := by
      simpa only [Complex.one_re, Complex.one_im] using
        S.fderiv_targetChart_tube_boundaryPoint ψ side z hw x (hx z) (hy z hzH) 1 a
    have hd₂ : fderiv ℝ g (z, x) (I, c) =
        fderiv ℝ (ψ ∘ S.tube) (w, x) (k • ((0, 1) : Point), c) := by
      simpa only [Complex.I_re, Complex.I_im] using
        S.fderiv_targetChart_tube_boundaryPoint ψ side z hw x (hx z) (hy z hzH) I c
    have hEq' : a + roundGraphSpatialPrincipal G φ u A.complexStructure (background w, x) c =
        k • -roundGraphSpatialZerothResidual G φ u A.complexStructure (background w, x) := hEq
    rw [hJet w (hwclosed z hzH)] at hEq'
    change fderiv ℝ g (z, x) (1, a) +
        roundSpatialBoundaryPrincipal ψ A side z (g (z, x)) (fderiv ℝ g (z, x) (I, c)) = _
    rw [hd₁, hd₂]
    exact roundGraphSpatial_chartEquation G φ u T S hTube A hHeight ψ w hw x (hx z)
      (hy z hzH) k a c hEq'
  · intro z hz
    exact congrArg ψ (hsame z hz).symm

end WeakChart

end JainFirst.Floer.V4

