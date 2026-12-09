module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import Mathlib.Tactic.Abel

/-! The actual weak solution in a preglued spatial tube has the physical
coordinate equation at each lower and upper adapted boundary chart. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E W : Type} [Fintype V] [Fintype E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label} {δ : ℝ}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "σ" => sphereProductForm D

/-- Exact pointwise covariance of the actual displaced residual. A real
source scale multiplies its height right-hand side. -/
theorem roundGraphSpatial_chartEquation_of_physicalCoefficients
    {Planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ Planes)
    (A : Floer.StripData (I := Iₛ) (M := P) σ)
    (hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞)
    (z : Point) (hz : z ∈ openStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius)
    (hy : S.tube (z, x) ∈ ψ.source) (k : ℝ) (a b : Fibre)
    (he : a + S.pairPrincipalInFrame A z x b =
        k • -S.pairZerothResidualInFrame A z x) :
    fderiv ℝ (ψ ∘ S.tube) (z, x) (k • ((1, 0) : Point), a) +
        roundSpatialChartPrincipal ψ A (z.2, ψ (S.tube (z, x)))
          (fderiv ℝ (ψ ∘ S.tube) (z, x) (k • ((0, 1) : Point), b)) =
      k • roundSpatialChartPrincipal ψ A (z.2, ψ (S.tube (z, x)))
        (roundSpatialChartHeightField ψ (roundGraphHeightAxes G φ X Y) (ψ (S.tube (z, x)))) := by
  let y := S.tube (z, x)
  let i : Fibre ≃L[ℝ] Fibre := S.tube_frame z x hx
  let J : Fibre →L[ℝ] Fibre := A.complexStructure.tangentEndomorphism (z.2, y)
  let E' : W →L[ℝ] W := roundSpatialChartPrincipal ψ A (z.2, ψ y)
  let L : Fibre →L[ℝ] W := mfderiv Iₛ 𝓘(ℝ, W) ψ y
  let ds : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun w ↦ S.tube (w, x)) z (1, 0)
  let dt : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun w ↦ S.tube (w, x)) z (0, 1)
  let Xh : Fibre := (σ).hamiltonianVectorField
    (sphereProductHeight (roundGraphHeightAxes G φ X Y)) y
  simp only [SpatialStripTube.pairPrincipalInFrame, SpatialStripTube.pairZerothResidualInFrame,
    dite_eq_left hx] at he
  have hX : (show Fibre from chordVectorField A z.2 y) = Xh :=
    congrFun (congrFun hHeight z.2) y
  have he' : a + i (J (i.symm b)) = k • -i (ds + J (dt - Xh)) := by
    have hh := he
    change a + i (J (i.symm b)) =
      k • -i (ds + J (dt - (show Fibre from chordVectorField A z.2 y))) at hh
    rwa [hX] at hh
  have hv : i.symm a + J (i.symm b) = k • -(ds + J (dt - Xh)) := by
    have h := congrArg i.symm he'
    simpa only [map_add, map_smul, map_neg, ContinuousLinearEquiv.symm_apply_apply] using h
  have hnative : k • ds + i.symm a + J (k • dt + i.symm b) = k • J Xh := by
    calc
      _ = (i.symm a + J (i.symm b)) + (k • ds + k • J dt) := by
        rw [map_add, map_smul]
        abel
      _ = _ := by
        rw [hv]
        simp only [map_sub, smul_neg, smul_add, smul_sub]
        abel
  let K := A.complexStructure.freeze z.2
  have htransfer (p : Fibre) : L (J p) = E' (L p) := by
    have h := K.mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph hy
      (ψ.mdifferentiableAt (by simp) hy)
      (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hy))
    exact (congrArg L (A.complexStructure.freeze_apply z.2 y p)).symm.trans
      (DFunLike.congr_fun h p)
  have hHeightChart : roundSpatialChartHeightField ψ (roundGraphHeightAxes G φ X Y) (ψ y) = L Xh := by
    let R (p : P) : W := mfderiv Iₛ 𝓘(ℝ, W) ψ p
      ((σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)) p)
    exact congrArg R (ψ.left_inv (show y ∈ ψ.source from hy))
  rw [S.fderiv_targetChart_tube ψ z hz x hx hy k (1, 0) a,
    S.fderiv_targetChart_tube ψ z hz x hx hy k (0, 1) b]
  change L (k • ds + i.symm a) + E' (L (k • dt + i.symm b)) =
    k • E' (roundSpatialChartHeightField ψ (roundGraphHeightAxes G φ X Y) (ψ y))
  rw [hHeightChart, ← htransfer, ← htransfer, ← map_add, hnative, map_smul]


variable [FiniteDimensional ℝ W]

/-- The exact local weak equation in any chosen target chart whose source
contains the actual image over the half-domain. The same theorem handles
the lower and upper edges, with the physical time and source sign retained. -/
theorem spatialSplice_isWeakCauchyRiemannOn_boundaryChart
    {Planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ Planes)
    (A : Floer.StripData (I := Iₛ) (M := P) σ)
    (hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (principal : Point → Fibre → Fibre →L[ℝ] Fibre) (lower : Point → Fibre → Fibre)
    (hCoefficients : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      principal w x = S.pairPrincipalInFrame A w x ∧ lower w x = S.pairZerothResidualInFrame A w x)
    (b : StripW1p δ Planes 4) (hb : b ∈ S.region) (side : Bool) (Ω : Opens ℂ)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞)
    (hΩ : (Ω : Set ℂ) ⊆ {z : ℂ | z.im < 1})
    (hSource : ∀ z ∈ (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im},
      stripMap (S.map b) (stripBoundaryPoint side z) ∈ ψ.source)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ principal (z.re,z.im) x)
      (fun z x ↦ -lower (z.re,z.im) x)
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
    have hEq' : a + principal w x c = k • -lower w x := hEq
    rw [(hCoefficients w hw x (hx z)).1,(hCoefficients w hw x (hx z)).2] at hEq'
    change fderiv ℝ g (z, x) (1, a) +
        roundSpatialBoundaryPrincipal ψ A side z (g (z, x)) (fderiv ℝ g (z, x) (I, c)) = _
    rw [hd₁, hd₂]
    exact roundGraphSpatial_chartEquation_of_physicalCoefficients G φ S A hHeight ψ w hw x (hx z)
      (hy z hzH) k a c hEq'
  · intro z hz
    exact congrArg ψ (hsame z hz).symm


end JainFirst.Floer.V4
