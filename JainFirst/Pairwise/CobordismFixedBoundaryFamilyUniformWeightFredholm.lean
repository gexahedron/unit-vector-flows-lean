module

public import JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightFredholm
public import JainFirst.Pairwise.CobordismFixedBoundaryFamilyFiniteEndRate
public import JainFirst.Pairwise.CobordismFixedBoundaryFamilyFramedEndWeights

/-! The exact frozen ends choose one positive weighted Fredholm interval
before the perturbation parameter, strip, physical frame, and tube. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local instance familyUniformWeightFredholmFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}

local notation "Ch" => (HamiltonianChord A (range j₀) (range j₁))
set_option quotPrecheck false in
local notation "Transverse" p:max q:max => IsCompl (LinearMap.range (mfderiv I₀ I j₀ p).toLinearMap)
  (LinearMap.range (mfderiv I₁ I j₁ q).toLinearMap)

/-- A single interval below the fixed-end spectral and geometric decay
rates works for the true derivative of the same geometrically realized
section for every original zero-H strip in a certified common-form
frame. The frame and chart appear after the interval, not before. -/
theorem exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {Λ D : Type} [Finite D] (family : Λ → StripData form)
    (hZero : ∀ k t y, (family k).hamiltonian (t,y) = 0)
    (p : D → N₀) (q : D → N₁) (hx : ∀ d, j₀ (p d) = j₁ (q d))
    (hTrans : ∀ d, Transverse (p d) (q d))
    (hCover : ∀ k (g : HamiltonianChord (family k) (range j₀) (range j₁)),
      ∃ d : D, j₀ (p d) = g.val chordStart)
    {K : Set (ℝ × M)} (hK : IsClosed K)
    (hEnd : ∀ d t, t ∈ Icc (0 : ℝ) 1 → (t,j₀ (p d)) ∉ K)
    (hFrozen : ∀ k z, z ∉ K →
      (family k).complexStructure.tangentEndomorphism z = A.complexStructure.tangentEndomorphism z) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∀ k {input output : HamiltonianChord (family k) (range j₀) (range j₁)}
        (u : Strip (family k) input output),
        (∀ d, CobordismFixedBoundaryEndReadoutJets I (stripMap u.map) (u.map (side d,mid)) (!d) r) ∧
        ∀ (F : CobordismFixedBoundaryAmbientFrame i u.map)
          (_hCommon : ∀ q v w, form.eval₂ (u.map q) (F.frame q v) (F.frame q w) =
            form.eval₂ (u.map (mid,mid)) v w)
          (_hF : ∀ d, CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r * |s|))),
          let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
          ∃ (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
            (C₀ : CobordismFixedBoundarySpatialSectionData (family k) T 0 P),
            ∀ δ : ℝ, 0 ≤ δ → δ < η →
              ∃ C : CobordismFixedBoundarySpatialSectionData (family k) T δ P,
                C.S.map 0 = u.map ∧ C.sectionMap 0 = 0 ∧ C.centreSymbol = C₀.centreSymbol ∧
                HasFDerivAt C.sectionMap C.linearization 0 ∧ C.linearization.IsFredholm := by
  obtain ⟨r,hr,hRates⟩ := exists_cobordismFixedBoundary_family_finiteEnd_uniformReadoutJets
    hω hJ₀ hL₀ hL₁ family hZero p q hx hTrans hK hEnd hFrozen
  obtain ⟨η,hη,hModels⟩ := exists_cobordismFixedBoundary_family_uniform_framedEndpointWeights (i := i)
    hω hJ₀ hL₀ hL₁ family p q hx hTrans (fun k d t ht ↦ hFrozen k (t,j₀ (p d)) (hEnd d t ht))
  refine ⟨r,hr,min η r,lt_min hη hr,min_le_right η r,?_⟩
  intro k input output u
  let g (d : Bool) := if d then input else output
  have hFace' (d : Bool) (t : ChordInterval) : u.map (side d,t) = (g d).val chordStart := by
    cases d
    · exact (u.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian (family k) (hZero k) output t)
    · exact (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian (family k) (hZero k) input t)
  have hFace (d : Bool) (t : ChordInterval) : u.map (side d,t) = u.map (side d,mid) :=
    (hFace' d t).trans (hFace' d mid).symm
  choose e he using fun d : Bool ↦ hCover k (g d)
  have hRead (d : Bool) : CobordismFixedBoundaryEndReadoutJets I (stripMap u.map)
      (u.map (side d,mid)) (!d) r := by
    rw [hFace' d mid]
    cases d
    · exact hRates k (e false) true u (he false)
    · exact hRates k (e true) false u (he true)
  refine ⟨hRead,?_⟩
  intro F hCommon hF P
  have hp' (d : Bool) : j₀ (p (e d)) = u.map (side d,mid) := (he d).trans (hFace' d mid).symm
  have hq' (d : Bool) : j₁ (q (e d)) = u.map (side d,mid) := (hx (e d)).symm.trans (hp' d)
  have hd (d : Bool) : Disjoint (mfderiv I₀ I j₀ (p (e d))).range (mfderiv I₁ I j₁ (q (e d))).range :=
    (hTrans (e d)).disjoint
  let x (b : Bool) := u.map (side (!b),mid)
  have hRead' (b : Bool) : CobordismFixedBoundaryEndReadoutJets I (stripMap u.map) (x b) b r := by
    cases b
    · exact hRead true
    · exact hRead false
  obtain ⟨T⟩ := exists_cobordismFixedBoundary_compactNativeTube i j₀ j₁ u.map F.matrix F.frame F.matrix_eq
    u.atLower u.atUpper
  obtain ⟨K, hK, hBd⟩ := exists_cobordismFixedBoundary_boundedMatrixDerivative F.matrix F.matrix_smooth hr.le hF
  obtain ⟨B, _, hB⟩ := exists_cobordismFixedBoundary_boundedActualFeatures i u.map F u.smooth hr.le hRead' hK hBd
  obtain ⟨C₀⟩ := exists_cobordismFixedBoundary_actualSpatialSection u (hZero k) F T u.atLower u.atUpper B hB 0 le_rfl
  refine ⟨T, C₀, ?_⟩
  intro δ hδ hsmall
  have hδη : |δ| < η := by
    simpa only [abs_of_nonneg hδ] using hsmall.trans_le (min_le_left η r)
  have hRaw := cobordismFixedBoundary_actualNativeFredholm_atMeasuredWeight u.atLower u.atUpper C₀ δ hδ
    hω.isNondegenerate hCommon hL₀ hL₁ u.smooth hr hFace hRead hF (fun d ↦ p (e d)) (fun d ↦ q (e d)) hp' hq' hd
    (fun d ↦ hModels (u₀ := u.map) k (e d) d F (hp' d) δ hδη)
  obtain ⟨C, hC, _, _, _⟩ := C₀.exists_reweight δ hδ
  have hFred : C.linearization.IsFredholm := by
    rw [C.linearization_eq_centreSymbol, hC]
    exact hRaw
  refine ⟨C, C.centre, ?_, hC, C.section_hasFDerivAt_zero, hFred⟩
  simp only [CobordismFixedBoundarySpatialSectionData.sectionMap, SpatialStripTube.spatialSection_zero]

end JainFirst.Pairwise
