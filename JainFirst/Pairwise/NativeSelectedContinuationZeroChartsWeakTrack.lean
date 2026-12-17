module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsTrackAdapted
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsInterior
public import JainFirst.Floer.V4.PairExistence.SpatialWeakBoundaryChain
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Native.BlockF2ClosedCore

/-! Carry the weak equation of the literal completed physical tube through
the adapted graph chart with the literal original Hamiltonian vector field.
A zero field on the collar is just a special case, not an assumption. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 JainFirst.Native.StripAnalysis NativeInterface.V2
open NativeInterface.V2.SpatialStripTube (continuationPrincipalInFrame continuationZerothResidualInFrame)
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "IG" => (ModelWithCorners.prod Ic I)
local notation "IV" => 𝓘(ℝ, V)

variable (S : SpatialStripTube I (M := M) δ planes) (side : Bool)

private def halfPhysicalGraph (q : ℂ × E) : ℂ × M :=
  (q.1, S.tube (stripBoundaryPoint side q.1, q.2))

/-- The original Hamiltonian in the adapted graph chart, including the
boundary-coordinate sign and the actual dependence on both source directions. -/
def continuationTrackForcing (D : ContinuationData form) (side : Bool)
    (ψ : PartialDiffeomorph IG IV (ℂ × M) V ∞) (z : ℂ) (v : V) : V :=
  let q := ψ.symm v
  mfderiv IG IV ψ q (0, stripBoundarySign side •
    D.complexStructure.tangentEndomorphism (stripBoundaryPoint side z, q.2)
      (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (stripBoundaryPoint side z, x)) q.2))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
private theorem fderiv_halfPhysicalGraph_chart
    (ψ : PartialDiffeomorph IG IV (ℂ × M) V ∞)
    (z : ℂ) (x : E) (hw : stripBoundaryPoint side z ∈ Floer.openStrip)
    (hx : x ∈ ball 0 S.radius) (hy : halfPhysicalGraph S side (z, x) ∈ ψ.source)
    (d : ℂ) (a : E) :
    fderiv ℝ (ψ ∘ halfPhysicalGraph S side) (z, x) (d, a) =
      mfderiv IG IV ψ (halfPhysicalGraph S side (z, x))
        (d, mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) (stripBoundaryPoint side z)
          (stripBoundarySign side • (d.re, d.im)) + (S.tube_frame (stripBoundaryPoint side z) x hx).symm a) := by
  let w := stripBoundaryPoint side z
  let k := stripBoundarySign side
  let pre (q : ℂ × E) := (stripBoundaryPoint side q.1, q.2)
  let A : (Point × E) →L[ℝ] E := mfderiv 𝓘(ℝ, Point × E) I S.tube (w, x)
  let B : (ℂ × E) →L[ℝ] (Point × E) :=
    ((k • Complex.equivRealProdCLM.toContinuousLinearMap).comp (ContinuousLinearMap.fst ℝ ℂ E)).prod
      (ContinuousLinearMap.snd ℝ ℂ E)
  have h₁ : HasFDerivAt (Prod.fst : ℂ × E → ℂ) (ContinuousLinearMap.fst ℝ ℂ E) (z, x) :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt (Prod.snd : ℂ × E → E) (ContinuousLinearMap.snd ℝ ℂ E) (z, x) :=
    hasFDerivAt_snd
  have hα : HasFDerivAt (stripBoundaryPoint side)
      (k • Complex.equivRealProdCLM.toContinuousLinearMap) ((Prod.fst : ℂ × E → ℂ) (z, x)) := by
    simpa only [k] using hasFDerivAt_stripBoundaryPoint side z
  have hcompα : HasFDerivAt (stripBoundaryPoint side ∘ (Prod.fst : ℂ × E → ℂ))
      ((k • Complex.equivRealProdCLM.toContinuousLinearMap).comp (ContinuousLinearMap.fst ℝ ℂ E))
      (z, x) := hα.comp (z, x) h₁
  have hpre : HasFDerivAt pre B (z, x) := hcompα.prodMk h₂
  have htube : MDifferentiableAt 𝓘(ℝ, Point × E) I S.tube (w, x) :=
    (S.tube_smooth.mdifferentiableOn (by simp) _ ⟨Ioo_subset_Icc_self hw, hx⟩).mdifferentiableAt
      (prod_mem_nhds (stripClosed_mem_nhds hw) (isOpen_ball.mem_nhds hx))
  have htubeD : HasMFDerivAt 𝓘(ℝ, Point × E) I S.tube (pre (z,x)) A :=
    htube.hasMFDerivAt
  have hpreD : HasMFDerivAt 𝓘(ℝ, ℂ × E) 𝓘(ℝ, Point × E) pre (z,x) B :=
    hpre.hasMFDerivAt
  have hcompD : HasMFDerivAt 𝓘(ℝ, ℂ × E) I (S.tube ∘ pre) (z,x) (A.comp B) :=
    htubeD.comp (z,x) hpreD
  have hD (c : Point) : mfderiv 𝓘(ℝ, Point) I (fun u ↦ S.tube (u, x)) w c = A (c, 0) := by
    let j (u : Point) := (u,x)
    have hu : HasFDerivAt j (ContinuousLinearMap.inl ℝ Point E) w :=
      (hasFDerivAt_id w).prodMk (hasFDerivAt_const x w)
    have hup : HasMFDerivAt 𝓘(ℝ, Point) 𝓘(ℝ, Point × E) j w
        (ContinuousLinearMap.inl ℝ Point E) := hu.hasMFDerivAt
    have huD : HasMFDerivAt 𝓘(ℝ, Point × E) I S.tube (j w) A := htube.hasMFDerivAt
    exact DFunLike.congr_fun (huD.comp w hup).mfderiv c
  have hD' (v : E) : (S.tube_frame w x hx).symm v = A (0, v) := by
    rw [S.tube_frame_symm w x hx]
    have hu : HasFDerivAt (fun u : E ↦ (w, u)) (ContinuousLinearMap.inr ℝ Point E) x :=
      (hasFDerivAt_const w x).prodMk (hasFDerivAt_id x)
    have h := mfderiv_comp _ htube hu.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hu.fderiv] at h
    exact DFunLike.congr_fun h v
  let G : (ℂ × E) →L[ℝ] (ℂ × E) := (ContinuousLinearMap.fst ℝ ℂ E).prod (A.comp B)
  have hfstD : HasMFDerivAt 𝓘(ℝ, ℂ × E) Ic Prod.fst (z,x) (ContinuousLinearMap.fst ℝ ℂ E) :=
    h₁.hasMFDerivAt
  have hgraphD : HasMFDerivAt 𝓘(ℝ, ℂ × E) IG (halfPhysicalGraph S side) (z,x) G :=
    hfstD.prodMk hcompD
  let L : (ℂ × E) →L[ℝ] V := mfderiv IG IV ψ (halfPhysicalGraph S side (z,x))
  have hψD : HasMFDerivAt IG IV ψ (halfPhysicalGraph S side (z,x)) L :=
    (ψ.mdifferentiableAt (by simp) hy).hasMFDerivAt
  have hTotal : HasFDerivAt (ψ ∘ halfPhysicalGraph S side) (L.comp G) (z,x) :=
    (hψD.comp (z,x) hgraphD).hasFDerivAt
  let c : Point := k • (d.re,d.im)
  have hv := DFunLike.congr_fun hTotal.fderiv (d,a)
  change fderiv ℝ (ψ ∘ halfPhysicalGraph S side) (z,x) (d,a) = L (d,A (c,a)) at hv
  have he : A (c,a) = A (c,0) + A (0,a) := by
    rw [← map_add]
    simp
  exact hv.trans (congrArg (fun e : E ↦ L (d,e)) (he.trans (congrArg₂ (· + ·) (hD c) (hD' a)).symm))

omit [FiniteDimensional ℝ V] in
/-- Pointwise first-jet push at an interior point of the half-window. This
works on formal derivative slots, so no differentiability of the unknown
completed state is assumed for the weak chain rule. -/
private theorem continuation_halfGraph_chartEquation
    (D : ContinuationData form) (ψ : PartialDiffeomorph IG IV (ℂ × M) V ∞)
    (z : ℂ) (x : E) (hw : stripBoundaryPoint side z ∈ Floer.openStrip)
    (hx : x ∈ ball 0 S.radius) (hy : halfPhysicalGraph S side (z, x) ∈ ψ.source)
    (a c : E)
    (hEq : a + S.continuationPrincipalInFrame D (stripBoundaryPoint side z) x c =
      stripBoundarySign side • -S.continuationZerothResidualInFrame D (stripBoundaryPoint side z) x) :
    fderiv ℝ (ψ ∘ halfPhysicalGraph S side) (z, x) (1, a) +
      (boundaryTrackComplex D side).chartPushforward ψ.toOpenPartialHomeomorph
        (ψ (halfPhysicalGraph S side (z,x)))
        (fderiv ℝ (ψ ∘ halfPhysicalGraph S side) (z, x) (Complex.I, c)) =
      continuationTrackForcing D side ψ z (ψ (halfPhysicalGraph S side (z,x))) := by
  let w := stripBoundaryPoint side z
  let y := S.tube (w, x)
  let k := stripBoundarySign side
  let f := S.tube_frame w x hx
  let J := D.complexStructure.tangentEndomorphism (w,y)
  let s := mfderiv 𝓘(ℝ, Point) I (fun u ↦ S.tube (u, x)) w ds
  let t := mfderiv 𝓘(ℝ, Point) I (fun u ↦ S.tube (u, x)) w dt
  let L : (ℂ × E) →L[ℝ] V := mfderiv IG IV ψ (z,y)
  let K := boundaryTrackComplex D side
  let X := form.hamiltonianVectorField (fun q ↦ D.hamiltonian (w,q)) y
  have hW : a + f (J (f.symm c)) = -(k • f (s + J (t - X))) := by
    simpa only [w, k, f, J, y, s, t, X, continuationPrincipalInFrame, continuationZerothResidualInFrame,
      dite_eq_left hx, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_neg] using hEq
  have hP : f.symm a + J (f.symm c) = -(k • (s + J (t - X))) := by
    have h := congrArg f.symm hW
    simpa only [map_add, map_neg, map_smul, ContinuousLinearEquiv.symm_apply_apply] using h
  have hPush : (k • s + f.symm a) + J (k • t + f.symm c) = k • J X := by
    rw [map_add, map_smul]
    calc
      _ = (f.symm a + J (f.symm c)) + k • (s + J t) := by rw [smul_add]; abel
      _ = _ := by rw [hP, map_sub, ← add_sub_assoc, smul_sub]; abel
  have hTransfer (v : TangentSpace IG (z,y)) :
      L (K (z,y) v) = K.chartPushforward ψ.toOpenPartialHomeomorph (ψ (z,y)) (L v) :=
    DFunLike.congr_fun (K.mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph hy
      (ψ.mdifferentiableAt (by simp) hy)
      (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hy))) v
  rw [fderiv_halfPhysicalGraph_chart S side ψ z x hw hx hy 1 a,
    fderiv_halfPhysicalGraph_chart S side ψ z x hw hx hy Complex.I c]
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, map_smul]
  change L (1, k • s + f.symm a) +
      K.chartPushforward ψ.toOpenPartialHomeomorph (ψ (z,y)) (L (Complex.I, k • t + f.symm c)) =
        continuationTrackForcing D side ψ z (ψ (z,y))
  rw [← hTransfer, ← map_add]
  let uₛ : TangentSpace IG (z,y) := ((1 : ℂ), k • s + f.symm a)
  let uₜ : TangentSpace IG (z,y) := (Complex.I, k • t + f.symm c)
  let Q : TangentSpace IG (z,y) := ((0 : ℂ), k • J X)
  have hz : uₛ + K (z,y) uₜ = Q := by
    rw [boundaryTrackComplex_apply]
    change ((1 : ℂ) + Complex.I * Complex.I, (k • s + f.symm a) + J (k • t + f.symm c)) =
      ((0 : ℂ), k • J X)
    exact Prod.ext (by simp [Complex.I_mul_I]) hPush
  have hψ : ψ.symm (ψ (z,y)) = (z,y) := ψ.left_inv hy
  change L (uₛ + K (z,y) uₜ) = _
  rw [hz, continuationTrackForcing, hψ]
  rfl

/-- A genuinely completed weak state, in the unmodified physical tube, has
the full inhomogeneous weak equation in its actual adapted graph chart. -/
theorem continuation_weak_in_adaptedTrackChart
    (D : ContinuationData form)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region) (Ω : Opens ℂ)
    (ψ : PartialDiffeomorph IG IV (ℂ × M) V ∞)
    (hWidth : (Ω : Set ℂ) ⊆ {z : ℂ | z.im < 1})
    (hSource : ∀ z ∈ (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im},
      (z, stripMap (S.map b) (stripBoundaryPoint side z)) ∈ ψ.source)
    (principal : Point → E → E →L[ℝ] E) (lower : Point → E → E)
    (hCoefficients : ∀ w ∈ Floer.openStrip, ∀ x ∈ ball (0 : E) S.radius,
      principal w x = S.continuationPrincipalInFrame D w x ∧
        lower w x = S.continuationZerothResidualInFrame D w x)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ principal (z.re,z.im) x) (fun z x ↦ -lower (z.re,z.im) x)
      (fun z ↦ S.fullBoundedValue b (z.re,z.im))) :
    IsWeakCauchyRiemannOn 4 ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im})
      (fun _ x ↦ (boundaryTrackComplex D side).chartPushforward ψ.toOpenPartialHomeomorph x)
      (continuationTrackForcing D side ψ) (fun z ↦ ψ (z, stripMap (S.map b) (stripBoundaryPoint side z))) := by
  let H : Set ℂ := (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}
  let α := stripBoundaryPoint side
  let ξ : ℂ → E := fun z ↦ S.fullBoundedValue b (α z)
  let pre : ℂ × E → Point × E := fun p ↦ (α p.1, p.2)
  let G := halfPhysicalGraph S side
  let U : Set (ℂ × E) := {z : ℂ | z.im < 1} ×ˢ ball 0 S.radius
  let O : Set (ℂ × E) := U ∩ G ⁻¹' ψ.source
  let Oplus : Set (ℂ × E) := O ∩ {p | 0 ≤ p.1.im}
  have hpre : ContDiff ℝ ∞ pre :=
    ((contDiff_stripBoundaryPoint side).comp contDiff_fst).prodMk contDiff_snd
  have hU : IsOpen U := (isOpen_lt Complex.continuous_im continuous_const).prod isOpen_ball
  have hPreU : MapsTo pre U (univ ×ˢ ball (0 : E) S.radius) :=
    fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  have hGcont : ContinuousOn G U :=
    continuousOn_fst.prodMk (S.continuousOn_tube_ball.comp hpre.continuous.continuousOn hPreU)
  have hO : IsOpen O := hGcont.isOpen_inter_preimage hU ψ.open_source
  have hPreO : MapsTo pre Oplus (Floer.closedStrip ×ˢ ball (0 : E) S.radius) := by
    intro p hp
    exact ⟨stripBoundaryPoint_closed side p.1 hp.2 hp.1.1.1.le, hp.1.1.2⟩
  have hGs : ContMDiffOn 𝓘(ℝ, ℂ × E) IG ∞ G Oplus :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk (S.tube_smooth.comp hpre.contMDiff.contMDiffOn hPreO)
  have hg : ContDiffOn ℝ ∞ (ψ ∘ G) Oplus :=
    (ψ.contMDiffOn.comp hGs (fun _ hp ↦ hp.1.2)).contDiffOn
  have hClosed (z : ℂ) (hz : z ∈ H) : α z ∈ Floer.closedStrip :=
    stripBoundaryPoint_closed side z hz.2 (hWidth hz.1).le
  have hx (z : ℂ) : ξ z ∈ ball 0 S.radius :=
    S.value_ball hb (closedStripValuePoint (α z))
  have hs (z : ℂ) (hz : z ∈ H) : G (z, ξ z) = (z, stripMap (S.map b) (α z)) :=
    Prod.ext rfl (S.stripMap_eq_tube_fullBoundedValue hb (hClosed z hz)).symm
  have hy (z : ℂ) (hz : z ∈ H) : G (z, ξ z) ∈ ψ.source := by rw [hs z hz]; exact hSource z hz
  have hGraph : ∀ z ∈ H, (z, ξ z) ∈ O := fun z hz ↦ ⟨⟨hWidth hz.1, hx z⟩, hy z hz⟩
  have hSubset : H ⊆ complexClosedStrip := fun z hz ↦ ⟨hz.2, (hWidth hz.1).le⟩
  have hf := (isWeakCauchyRiemannOn_stripBoundaryMap side hWeak).mono hSubset
  have hPush := isWeakCauchyRiemannOn_comp_graph_halfPlane
    (Ω := Ω) (p := 4) (g := ψ ∘ G) (W := O)
    (J' := fun _ p ↦ (boundaryTrackComplex D side).chartPushforward ψ.toOpenPartialHomeomorph p)
    (η' := continuationTrackForcing D side ψ) (by norm_num) hf hO (hg.of_le (by simp)) hGraph
  refine (hPush ?_).congr ?_
  · intro z hz a c hEq
    have hzH : z ∈ H := interior_subset hz
    have hzim : 0 < z.im := ((interior_inter_setOf_im_nonneg Ω.isOpen).subset hz).2
    have hw : α z ∈ Floer.openStrip := stripBoundaryPoint_open side z hzim (hWidth hzH.1)
    change a + principal (α z) (ξ z) c =
      stripBoundarySign side • -lower (α z) (ξ z) at hEq
    rw [(hCoefficients _ hw _ (hx z)).1, (hCoefficients _ hw _ (hx z)).2] at hEq
    exact continuation_halfGraph_chartEquation S side D ψ z (ξ z) hw
      (hx z) (hy z hzH) a c hEq
  · intro z hz
    exact congrArg ψ (hs z hz)

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
