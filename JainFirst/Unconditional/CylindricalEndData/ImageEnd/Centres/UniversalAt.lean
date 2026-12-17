module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.AmbientAction
public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertUniversalAt
public import JainFirst.Pairwise.CobordismFixedBoundaryNormedJointSection
import all JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.StripComplexRealization
import all JainFirst.Native.NativeRelativeHilbertDerivative
import all JainFirst.Native.NativeRelativeAmbientAction

/-!
# Package JC (c2): universal surjectivity and the joint centre of a final-frame Hilbert family (agent `ijc`)

Re-typing of `exists_cobordismFixedBoundary_hilbertUniversalSurjective_at`
(`Pairwise/CobordismFixedBoundaryHilbertUniversalAt.lean:66`) and of its gluing with the normed joint section
(`exists_cobordismFixedBoundary_hilbertJointSection_at`, `CobordismFixedBoundaryHilbertJointSectionAt.lean:56`) to the
**final-frame** family `a ↦ chordFinalFrameData (B a)` of a Hilbert family `B` in the original frame (one Hamiltonian,
the coefficient `C₀ + nativeRelativeHilbertCoefficient (θ a)` about `J`). Same engine and same pointwise
surjectivity: the visited window lives at the final-frame points whose **physical** point
`Φ q = (q.1, chordFlow (B a₀) 1 q.1 q.2)` is in the active region (`Φ` is a homeomorphism of `ℝ × M`, so the
time–target injectivity of the visit transfers), the ambient operator is the conjugated one of
`exists_finalFrame_smoothAmbientAction` (frame `F⁻¹ ∘ e⁻¹`, velocity `e ∂ₜu`, `e` injective), the parameter
derivative is that of `exists_finalFrame_hilbertWeightedDerivative_at`, and the cokernel tests, the supported window
and `surjective_stripWeightedUniversal_of_hilbertWindow` are used as they are. The frozen set `K` is in final-frame
coordinates; the companion support is its physical image `Φ '' K`.

* `exists_finalFrame_hilbertUniversalSurjective_at`;
* `exists_finalFrame_hilbertJointSection_at` — the conclusion shape of `ImageJointCentreAt`.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Manifold

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block.F3 JainFirst.Native.StripAnalysis JainFirst.UREG

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 100000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance finalFrameUniversalFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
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

/-- The physical-point map `(t, x) ↦ (t, chordFlow A₀ 1 t x)` is a homeomorphism of `ℝ × M`. -/
def physicalHomeomorph (hform : form.IsNondegenerate) (A₀ : StripData form) : Time ≃ₜ Time where
  toFun q := (q.1, chordFlow A₀ 1 q.1 q.2)
  invFun q := (q.1, chordFlow A₀ q.1 1 q.2)
  left_inv q := by
    dsimp only
    rw [chordFlow_trans A₀ hform, chordFlow_self]
  right_inv q := by
    dsimp only
    rw [chordFlow_trans A₀ hform, chordFlow_self]
  continuous_toFun := continuous_fst.prodMk ((chordFlow_contMDiff A₀ hform).continuous.comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk ((chordFlow_contMDiff A₀ hform).continuous.comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))

/-- **Package JC (c2): universal surjectivity at a visit, final frame.** At every nonstationary zero-Hamiltonian
strip `u` whose physical point visits the active dictionary region, the weighted state derivative and the Hilbert
parameter derivative of the final-frame family are jointly onto. -/
theorem exists_finalFrame_hilbertUniversalSurjective_at
    (hω : form.IsSymplectic) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (J : SmoothAlmostComplexStructure I M)
    (hCompat : ∀ x, (hω.isNondegenerate.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (normalize : W → M) {U : Set W} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ,W) I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (C₀ : ∀ q : Time, EndAt q.2)
    (hSmooth₀ : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (C₀ q)))
    (D : Compacts (ℝ × W)) (χ : ℝ × W → ℝ) (hχ : ContDiff ℝ ∞ χ) {r : ℝ} (hr : 0 < r)
    (B : Λ → StripData form) (a₀ : Λ)
    (hBH : ∀ a, (B a).hamiltonian = (B a₀).hamiltonian)
    (hBs : JointStripComplexSmooth (fun a ↦ (B a).complexStructure))
    (hCoeff : ∀ a (q : Time),
      (fun C : EndAt q.2 ↦
        C.toLinearMap ∈ (hω.isNondegenerate.symplecticFormAt q.2).compatibleCayleyBall
          (J.almostComplexStructureAt q.2) ∧
        (B a).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show End from J.toEndomorphism q.2) C)
      (C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ
        ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q))
    {K : Set Time} (hK : IsCompact K)
    (hOff : ∀ q ∉ K, χ (q.1, i (chordFlow (B a₀) 1 q.1 q.2)) = 0)
    (hFix : ∀ a q, (a = a₀ ∨ q ∉ K) →
      (chordFinalFrameData (B a) hω).complexStructure.tangentEndomorphism q =
        A.complexStructure.tangentEndomorphism q)
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      (t.val, (if out then output else input).val t) ∉ K)
    (hFred : C.linearization.IsFredholm) (hu : u.Nonstationary)
    (hHit : ∃ z ∈ openStrip, χ (z.2, i (chordFlow (B a₀) 1 z.2 (stripMap u.map z))) ≠ 0 ∧
      (z.2, i (chordFlow (B a₀) 1 z.2 (stripMap u.map z))) ∈ interior (D : Set (ℝ × W))) :
    ∃ (P₀ : Λ → StripLp (E := E) 4) (L : Λ →L[ℝ] StripLp (E := E) 4),
      P₀ a₀ = C.sectionMap 0 ∧ ContDiff ℝ ∞ P₀ ∧ HasFDerivAt P₀ L a₀ ∧
      (∀ a, P₀ a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (F.frame (stripParameter z.1, chordParameter z.2)).symm
          (stripResidual (chordFinalFrameData (B a) hω) u.map z)) ∧
      Surjective (C.linearization.coprod L) := by
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
  let hform := hω.isNondegenerate
  let c (q : Time) := C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ (θ a₀) q
  have hc : ∀ q, (c q).toLinearMap ∈
      (hform.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2) :=
    fun q ↦ (hCoeff a₀ q).1
  have hBase : ∀ q, (B a₀).complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2) (c q) := fun q ↦ (hCoeff a₀ q).2
  have hRaw := contMDiff_nativeRelativeHilbertCoefficient form hform J i normalize
    hU i.contMDiff hN hdom hleft D χ hχ
  have hSmooth : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (c q)) :=
    hSmooth₀.add_sectionAlong
      (hRaw.comp ((contMDiff_const (c := θ a₀)).prodMk contMDiff_id))
  obtain ⟨P₀,L,hP,hPs,hL,hRead,hParam⟩ :=
    exists_finalFrame_hilbertWeightedDerivative_at u C hω hZero J normalize C₀ D χ r (B a₀) B a₀ hBH hBs
      hCoeff hK.isClosed hFix hEnd
  refine ⟨P₀,L,hP,hPs,hL,hRead,?_⟩
  let Φ := physicalHomeomorph hform (B a₀)
  have hKp : IsCompact (Φ '' K) := hK.image Φ.continuous
  have hOffP (q : Time) (hq : q ∉ Φ '' K) : χ (q.1, i q.2) = 0 := by
    have hq' : Φ.symm q ∉ K := fun h ↦ hq ⟨Φ.symm q, h, Φ.apply_symm_apply q⟩
    have h := hOff _ hq'
    have he : Φ (Φ.symm q) = q := Φ.apply_symm_apply q
    calc χ (q.1, i q.2) = χ ((Φ (Φ.symm q)).1, i (Φ (Φ.symm q)).2) := by rw [he]
      _ = 0 := h
  obtain ⟨R,hR,hRread⟩ := exists_finalFrame_smoothAmbientAction u C hω J hCompat normalize hU hN hdom
    hleft (B a₀) c hc hSmooth hBase χ hχ hKp hOffP
  obtain ⟨radius,hradius,hTail⟩ :=
    exists_cobordismFixedBoundary_supportedWindow_of_endFaces u hK.isClosed hEnd
  have hRtail (w : Point) (hw : w ∈ openStrip) (hwR : radius ≤ |w.1|) : R w = 0 := by
    rw [hRread w hw, hOff _ (hTail w (Ioo_subset_Icc_self hw) hwR), zero_smul]
  let j (p : Time) : ℝ × W := (p.1, i (chordFlow (B a₀) 1 p.1 p.2))
  have hj : IsInducing j :=
    (IsInducing.id.prodMap i.isEmbedding.isInducing).comp Φ.isInducing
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
    obtain ⟨hχw,hD⟩ : χ (j (q w)) ≠ 0 ∧ j (q w) ∈ interior (D : Set (ℝ × W)) := hwO
    have hBound : |w.1| ≤ radius := by
      by_contra! hFar
      exact hχw (hOff _ (hTail w (Ioo_subset_Icc_self hw) hFar.le))
    refine ⟨hD,hBound,?_⟩
    change Surjective (R w)
    rw [hRread w hw]
    let y : M := chordFlow (B a₀) 1 w.2 (stripMap u.map w)
    let et : E ≃L[ℝ] E := finalTransport hω (B a₀) (q w)
    let v : E := mfderiv 𝓘(ℝ, Point) I (stripMap u.map) w dt
    have hv : et v ≠ 0 := fun h ↦ hVel (et.injective (h.trans et.map_zero.symm))
    have hSurj := surjective_nativeCompatibleAmbientAction form J i normalize hU
      i.contMDiff hN hdom hleft hform y (hCompat _) (c (w.2, y)) (hc (w.2, y)) (et v) hv
      (et.symm.trans (F.frame (stripParameter w.1,chordParameter w.2)).symm)
    rw [← ContinuousLinearEquiv.comp_coe] at hSurj
    intro b
    obtain ⟨a,ha⟩ := hSurj ((χ (w.2, i y))⁻¹ • b)
    exact ⟨a,by rw [smul_apply,ha,smul_smul,mul_inv_cancel₀ hχw,one_smul]⟩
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

/-- **Package JC (c2+d): the joint centre of a final-frame Hilbert family** (re-typing of
`exists_cobordismFixedBoundary_hilbertJointSection_at`): the parameter section, the certified normed joint section
frozen off `K`, and the onto joint derivative. -/
theorem exists_finalFrame_hilbertJointSection_at
    (hω : form.IsSymplectic) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (J : SmoothAlmostComplexStructure I M)
    (hCompat : ∀ x, (hω.isNondegenerate.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (normalize : W → M) {U : Set W} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ,W) I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (C₀ : ∀ q : Time, EndAt q.2)
    (hSmooth₀ : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (C₀ q)))
    (D : Compacts (ℝ × W)) (χ : ℝ × W → ℝ) (hχ : ContDiff ℝ ∞ χ) {r : ℝ} (hr : 0 < r)
    (B : Λ → StripData form) (a₀ : Λ)
    (hBH : ∀ a, (B a).hamiltonian = (B a₀).hamiltonian)
    (hBs : JointStripComplexSmooth (fun a ↦ (B a).complexStructure))
    (hCoeff : ∀ a (q : Time),
      (fun C : EndAt q.2 ↦
        C.toLinearMap ∈ (hω.isNondegenerate.symplecticFormAt q.2).compatibleCayleyBall
          (J.almostComplexStructureAt q.2) ∧
        (B a).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show End from J.toEndomorphism q.2) C)
      (C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ
        ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q))
    {K : Set Time} (hK : IsCompact K)
    (hOff : ∀ q ∉ K, χ (q.1, i (chordFlow (B a₀) 1 q.1 q.2)) = 0)
    (hFix : ∀ a q, (a = a₀ ∨ q ∉ K) →
      (chordFinalFrameData (B a) hω).complexStructure.tangentEndomorphism q =
        A.complexStructure.tangentEndomorphism q)
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      (t.val, (if out then output else input).val t) ∉ K)
    (hFred : C.linearization.IsFredholm) (hu : u.Nonstationary)
    (hHit : ∃ z ∈ openStrip, χ (z.2, i (chordFlow (B a₀) 1 z.2 (stripMap u.map z))) ≠ 0 ∧
      (z.2, i (chordFlow (B a₀) 1 z.2 (stripMap u.map z))) ∈ interior (D : Set (ℝ × W)))
    {margin : ℝ} (hMargin : 0 < margin) :
    ∃ (P₀ : Λ → StripLp (E := E) 4) (L : Λ →L[ℝ] StripLp (E := E) 4),
      P₀ a₀ = C.sectionMap 0 ∧
      Nonempty (CobordismFixedBoundaryNormedJointSection u C (fun a ↦ chordFinalFrameData (B a) hω) a₀
        P₀ L K margin) ∧
      Surjective (C.linearization.coprod L) := by
  obtain ⟨P₀,L,hP,_,hPD,hRead,hOnto⟩ :=
    exists_finalFrame_hilbertUniversalSurjective_at u C hω hZero J hCompat normalize hU hN hdom hleft
      C₀ hSmooth₀ D χ hχ hr B a₀ hBH hBs hCoeff hK hOff hFix hEnd hFred hu hHit
  have hBH' (a : Λ) : (chordFinalFrameData (B a) hω).hamiltonian = A.hamiltonian :=
    ContMDiffMap.ext fun q ↦ (hZero q.1 q.2).symm
  have hBs' := jointStripComplexSmooth_finalFrame hω (B a₀) B hBH hBs
  exact ⟨P₀,L,hP,exists_cobordismFixedBoundary_normedJointSection_at
    u C hZero (fun a ↦ chordFinalFrameData (B a) hω) a₀ hBH' hBs' hK.isClosed hFix hEnd P₀ L hPD hRead
      hMargin,hOnto⟩

end JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres
