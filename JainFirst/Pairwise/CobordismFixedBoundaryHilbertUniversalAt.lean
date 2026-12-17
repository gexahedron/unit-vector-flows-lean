module

public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertWeightedAt
public import JainFirst.Pairwise.CobordismFixedBoundarySmoothAmbientAction
public import JainFirst.Pairwise.CobordismFixedBoundaryFreeRegion
public import JainFirst.Pairwise.CobordismFixedBoundarySupportedWindow
public import JainFirst.Native.StripAnalysis.RelativeAmbientComplexWindow
import all JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.StripComplexRealization
import all JainFirst.Native.NativeRelativeHilbertDerivative
import all JainFirst.Native.NativeRelativeAmbientAction

/-! A visited free window detects every cokernel of the actual weighted state derivative. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis Native.Slice.Block.F3 JainFirst.Native.StripAnalysis JainFirst.UREG

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 100000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance currentHilbertWindowFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)


local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local notation "Ω" => openComplexStrip
local notation "μ" => (volume.restrict openComplexStrip : Measure ℂ)
local notation "Time" => (ℝ × M)
local notation "Λ" => HilbertParameters
local notation "End" => (E →L[ℝ] E)
local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)

/-- The actual weighted state and Hilbert derivatives are jointly onto
at every nonstationary original zero-H strip with a visit to the active
dictionary region. The same datum, chart, positive weight, and full ends
are retained. This assertion takes neither a finite strip list nor a
supplied finite cokernel test family. -/
theorem exists_cobordismFixedBoundary_hilbertUniversalSurjective_at
    (hform : form.IsNondegenerate) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (J : SmoothAlmostComplexStructure I M)
    (hCompat : ∀ x, (hform.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (normalize : W → M) {U : Set W} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ,W) I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (C₀ : ∀ q : Time, EndAt q.2)
    (hSmooth₀ : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (C₀ q)))
    (D : Compacts (ℝ × W)) (χ : ℝ × W → ℝ) (hχ : ContDiff ℝ ∞ χ) {r : ℝ} (hr : 0 < r)
    (B : Λ → StripData form) (a₀ : Λ)
    (hBH : ∀ a, (B a).hamiltonian = A.hamiltonian)
    (hBs : JointStripComplexSmooth (fun a ↦ (B a).complexStructure))
    (hCoeff : ∀ a (q : Time),
      (fun C : EndAt q.2 ↦
        C.toLinearMap ∈ (hform.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2) ∧
        (B a).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show End from J.toEndomorphism q.2) C)
      (C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ
        ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q))
    {K : Set Time} (hK : IsCompact K) (hOff : ∀ q ∉ K, χ (q.1,i q.2) = 0)
    (hFix : ∀ a q, (a = a₀ ∨ q ∉ K) →
      (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      (t.val, (if out then output else input).val t) ∉ K)
    (hFred : C.linearization.IsFredholm) (hu : u.Nonstationary)
    (hHit : ∃ z ∈ openStrip, χ (z.2,i (stripMap u.map z)) ≠ 0 ∧
      (z.2,i (stripMap u.map z)) ∈ interior (D : Set (ℝ × W))) :
    ∃ (P₀ : Λ → StripLp (E := E) 4) (L : Λ →L[ℝ] StripLp (E := E) 4),
      P₀ a₀ = C.sectionMap 0 ∧ ContDiff ℝ ∞ P₀ ∧ HasFDerivAt P₀ L a₀ ∧
      (∀ a, P₀ a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual (B a) u.map z)) ∧
      Surjective (C.linearization.coprod L) := by
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
  let c (q : Time) := C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ (θ a₀) q
  have hc : ∀ q, (c q).toLinearMap ∈
      (hform.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2) :=
    fun q ↦ (hCoeff a₀ q).1
  have hA : ∀ q, A.complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2) (c q) := fun q ↦
    (hFix a₀ q (Or.inl rfl)).symm.trans (hCoeff a₀ q).2
  have hRaw := contMDiff_nativeRelativeHilbertCoefficient form hform J i normalize
    hU i.contMDiff hN hdom hleft D χ hχ
  have hSmooth : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (c q)) :=
    hSmooth₀.add_sectionAlong
      (hRaw.comp ((contMDiff_const (c := θ a₀)).prodMk contMDiff_id))
  obtain ⟨P₀,L,hP,hPs,hL,hRead,hParam⟩ :=
    exists_cobordismFixedBoundary_hilbertWeightedDerivative_at u C hform hZero J normalize
      C₀ D χ r B a₀ hBH hBs hCoeff hK.isClosed hFix hEnd
  refine ⟨P₀,L,hP,hPs,hL,hRead,?_⟩
  obtain ⟨R,hR,hRread⟩ := exists_cobordismFixedBoundary_smoothAmbientAction
    u C hform hZero J hCompat normalize hU hN hdom hleft c hc hSmooth hA χ hχ hK hOff
  obtain ⟨radius,hradius,hTail⟩ :=
    exists_cobordismFixedBoundary_supportedWindow_of_endFaces u hK.isClosed hEnd
  have hRtail (w : Point) (hw : w ∈ openStrip) (hwR : radius ≤ |w.1|) : R w = 0 := by
    rw [hRread w hw, hOff _ (hTail w (Ioo_subset_Icc_self hw) hwR), zero_smul]
  let j (p : Time) : ℝ × W := (p.1,i p.2)
  have hj : IsInducing j := IsInducing.id.prodMap i.isEmbedding.isInducing
  let O : Set Time := j ⁻¹' ({p : ℝ × W | χ p ≠ 0} ∩ interior (D : Set (ℝ × W)))
  have hO : IsOpen O := ((isOpen_ne.preimage hχ.continuous).inter isOpen_interior).preimage hj.continuous
  obtain ⟨G,hG,hGne,hFree⟩ := exists_cobordismFixedBoundary_zeroH_regularVisit u i hZero hu hO hHit
  let e := Complex.equivRealProdCLM
  let k := (nativeComplexStripLpEquiv (V := E) 4).toContinuousLinearEquiv
  let Lc := k.toContinuousLinearMap.comp C.linearization
  let Bc := k.toContinuousLinearMap.comp L
  have hLc : Lc.IsFredholm := k.isFredholm.comp hFred
  obtain ⟨Jcr,Scr,hJcr,hScr,hJsq,hTests⟩ := cobordismFixedBoundary_actualComplexInteriorTests u C
  let q (w : Point) : Time := (w.2,stripMap u.map w)
  have hq : Continuous q := continuous_snd.prodMk (u.map.continuous.comp
    ((continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)))
  let q' : C(ℂ, ℝ × W) := ⟨j ∘ q ∘ e, hj.continuous.comp (hq.comp e.continuous)⟩
  let Gc := e ⁻¹' G
  have hGc : IsOpen Gc := hG.preimage e.continuous
  have hGcne : Gc.Nonempty := hGne.preimage e.surjective
  have hGcΩ : Gc ⊆ Ω := fun z hz ↦ (hFree (e z) hz).1
  have hAmbient (z : ℂ) (hz : z ∈ Gc) : q' z ∈ interior (D : Set (ℝ × W)) ∧
      |z.re| ≤ radius ∧ Surjective (R (z.re,z.im)) := by
    let w := e z
    obtain ⟨hw,hwO,hVel,_⟩ := hFree w hz
    obtain ⟨hχw,hD⟩ : χ (w.2,i (stripMap u.map w)) ≠ 0 ∧
        (w.2,i (stripMap u.map w)) ∈ interior (D : Set (ℝ × W)) := hwO
    have hBound : |w.1| ≤ radius := by
      by_contra! hFar
      exact hχw (hOff _ (hTail w (Ioo_subset_Icc_self hw) hFar.le))
    refine ⟨hD,hBound,?_⟩
    change Surjective (R w)
    rw [hRread w hw]
    have hSurj := surjective_nativeCompatibleAmbientAction form J i normalize hU
      i.contMDiff hN hdom hleft hform (stripMap u.map w) (hCompat _) (c (q w)) (hc (q w))
      (show E from mfderiv 𝓘(ℝ, Point) I (stripMap u.map) w dt) hVel
      (F.frame (stripParameter w.1,chordParameter w.2)).symm
    intro y
    obtain ⟨b,hb⟩ := hSurj ((χ (w.2,i (stripMap u.map w)))⁻¹ • y)
    exact ⟨b,by rw [smul_apply,hb,smul_smul,mul_inv_cancel₀ hχw,one_smul]⟩
  have hInj (z : ℂ) (hz : z ∈ Gc) : (𝓝 (q' z)).comap q' ≤ 𝓝 z := by
    change (𝓝 (j (q (e z)))).comap (j ∘ q ∘ e) ≤ 𝓝 z
    rw [← Filter.comap_comap, ← Filter.comap_comap, ← hj.nhds_eq_comap]
    exact (Filter.comap_mono (hFree (e z) hz).2.2.2).trans
      (e.toHomeomorph.isInducing.nhds_eq_comap z).symm.le
  let dθ := fderiv ℝ θ a₀
  have hdθ : Surjective dθ := surjective_fderiv_univBall hr a₀
  have hBc (a : Λ) : Bc a =ᵐ[μ] fun z ↦ Real.exp (δ * |z.re|) •
      R (z.re,z.im) (smoothAmbientHilbertMap D (dθ a) (q' z)) := by
    have hmp := stripRealProd_measurePreserving.quasiMeasurePreserving
    filter_upwards [nativeComplexStripLpEquiv_ae 4 (L a), hmp.ae_eq_comp (hParam a),
      ae_restrict_mem openComplexStrip.isOpen.measurableSet] with z h₁ h₂ hz
    let w : Point := (z.re,z.im)
    change (Bc a) z = (L a) w at h₁
    simp only [Function.comp_apply] at h₂
    change (L a) w = _ at h₂
    rw [h₁,h₂,show R (z.re,z.im) = _ from hRread w (show w ∈ openStrip from hz),smul_apply]
    rfl
  have hOnto := surjective_stripWeightedUniversal_of_hilbertWindow Lc Bc hLc δ hradius.le
    (hJcr.of_le (by norm_num)) (hScr.of_le (by norm_num)) hJsq hTests
    D q' R hR.continuousOn hRtail dθ hdθ hBc hGc hGcne hGcΩ hAmbient hInj
  intro f
  obtain ⟨b,hb⟩ := hOnto (k f)
  refine ⟨b,k.injective ?_⟩
  change k (C.linearization b.1 + L b.2) = k f
  rw [map_add]
  exact hb

end JainFirst.Pairwise
