module

public import JainFirst.Pairwise.CobordismFixedBoundaryCentreReadout
public import JainFirst.Pairwise.CobordismFixedBoundaryFamilyFramedEndWeights
public import JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile
public import JainFirst.Native.GluingConstantStrip
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# S1, part G2: the constant model at a stationary strip

Agent `sta` (5 Dec 2026), package S1 of `research/agents/cyl_regularity/survey/PLAN.md`; manuscript
regularity paragraph, "stationary strips by the constant model".

* `map_eq_of_not_nonstationary`: for a zero-Hamiltonian datum a stationary strip is the constant map at the
  start point of its input chord.
* `constantFrame`: the identity physical frame of a constant compactified map (`constantFrame_common`: it
  carries the common symplectic form; `constantFrame_profile`: it has every end-matrix profile).
* `tracePlanes_constantFrame`: in this frame the weighted trace planes are the physical endpoint planes
  `cobordismFixedBoundary_physicalEndpointPlanes` of the chord point.
* `readout_line_vanish`: along a straight feature line on which a smooth readout and its vertical derivative are
  constant, the line derivative of the readout and its first vertical variation vanish (symmetry of second
  derivatives).
* `centreSymbol_ae_of_constant`: the centre symbol of **every** original weighted section over the identity frame
  of a constant zero-H strip at `x₀` is a.e. the translation-invariant end symbol
  `q ↦ q.2.1 + J(t, x₀) q.2.2` (`familyEndWeightModel`): the principal part is the physical end complex and the
  zeroth-order part vanishes.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CylindricalRegularity.Stationary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "mid" => stripTransportMidpoint
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance stationaryConstantFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## Stationary zero-H strips are constant -/

/-- The compactified strip parameter has dense range. -/
theorem denseRange_stripParameter : DenseRange stripParameter := by
  have hc : IsPreconnected (closure (range stripParameter)) :=
    (isPreconnected_range continuous_stripParameter).closure
  have h₀ : chordStart ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atBot
      (Eventually.of_forall fun s ↦ mem_range_self s)
  have h₁ : chordFinish ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atTop
      (Eventually.of_forall fun s ↦ mem_range_self s)
  intro r
  exact hc.Icc_subset h₀ h₁ ⟨r.property.1, r.property.2⟩

section Constant

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}

/-- A stationary strip of a zero-Hamiltonian datum is the constant map at the start point of its input chord,
on the whole compactified square. -/
theorem map_eq_of_not_nonstationary {A : StripData form} (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (hu : ¬ u.Nonstationary) (q : Square) : u.map q = input.val chordStart := by
  have hs : ∀ (s s' : ℝ) (t : ChordInterval),
      u.map (stripParameter s, t) = u.map (stripParameter s', t) := fun s s' t ↦ by
    by_contra h
    exact hu ⟨s, s', t, h⟩
  obtain ⟨r, t⟩ := q
  have hEq : (fun x : ChordInterval ↦ u.map (x, t)) = fun _ ↦ u.map (stripParameter 0, t) := by
    apply denseRange_stripParameter.equalizer
      (u.map.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    funext s
    exact hs s 0 t
  have hr : u.map (r, t) = u.map (stripParameter 0, t) := congrFun hEq r
  have hf : u.map (chordFinish, t) = u.map (stripParameter 0, t) := congrFun hEq chordFinish
  rw [hr, ← hf, u.atInput t]
  exact JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t

end Constant

/-! ## The identity frame of a constant map -/

section Frame

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

/-- The identity physical frame of a constant compactified map with value `x₀`; its ambient matrix is the
constant inclusion derivative at `x₀`. -/
def constantFrame (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M)) (x₀ : M)
    (hu : ∀ q, u q = x₀) : CobordismFixedBoundaryAmbientFrame i u where
  frame _ := ContinuousLinearEquiv.refl ℝ E
  matrix := ContinuousMap.const Square (show E →L[ℝ] W from mfderiv I 𝓘(ℝ, W) i x₀)
  matrix_eq q v := by
    change mfderiv I 𝓘(ℝ, W) i x₀ v = mfderiv I 𝓘(ℝ, W) i (u q) v
    rw [hu q]
  matrix_smooth := (contDiffOn_const (c := (show E →L[ℝ] W from mfderiv I 𝓘(ℝ, W) i x₀))).congr
    fun _ _ ↦ rfl

theorem constantFrame_matrix (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M)) (x₀ : M)
    (hu : ∀ q, u q = x₀) :
    (constantFrame i u x₀ hu).matrix =
      ContinuousMap.const Square (show E →L[ℝ] W from mfderiv I 𝓘(ℝ, W) i x₀) :=
  rfl

/-- The identity frame has every end-matrix profile (its matrix is constant). -/
theorem constantFrame_profile (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M)) (x₀ : M)
    (hu : ∀ q, u q = x₀) (d : Bool) {ρ : ℝ → ℝ} (hρ : ∀ s, 0 ≤ ρ s) :
    CobordismFixedBoundaryMatrixProfile (constantFrame i u x₀ hu).matrix d ρ :=
  CobordismFixedBoundaryMatrixProfile.const _ d (Eventually.of_forall hρ)

variable [IsManifold I ∞ M]

/-- The identity frame carries the common symplectic form of the constant map. -/
theorem constantFrame_common {form : SmoothTwoForm I M}
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M)) (x₀ : M) (hu : ∀ q, u q = x₀)
    (q : Square) (v w : E) :
    form.eval₂ (u q) ((constantFrame i u x₀ hu).frame q v) ((constantFrame i u x₀ hu).frame q w) =
      form.eval₂ (u (mid, mid)) v w := by
  change form.eval₂ (u q) v w = form.eval₂ (u (mid, mid)) v w
  rw [hu q, hu (mid, mid)]

end Frame

section Planes

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- In the identity frame of a constant map at `x₀`, the weighted trace planes are the physical endpoint planes
of any preimages `p`, `q` of `x₀` on the two embedded sides. -/
theorem tracePlanes_constantFrame (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (x₀ : M) (hu : ∀ q, u q = x₀)
    (h₀ : ∀ s, u (s, chordStart) ∈ range j₀) (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁)
    {p : N₀} {q : N₁} (hp : j₀ p = x₀) (hq : j₁ q = x₀) :
    cobordismFixedBoundaryTracePlanes j₀ j₁ u (constantFrame i u x₀ hu).frame h₀ h₁ =
      cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I) j₀ j₁ p q := by
  funext b s
  cases b
  · have hc : (h₀ (stripParameter s)).choose = p :=
      j₀.isSmoothEmbedding.isEmbedding.injective
        ((h₀ (stripParameter s)).choose_spec.trans ((hu _).trans hp.symm))
    ext v
    change v ∈ (mfderiv I₀ I j₀ (h₀ (stripParameter s)).choose).range ↔
      v ∈ (mfderiv I₀ I j₀ p).range
    rw [hc]
  · have hc : (h₁ (stripParameter s)).choose = q :=
      j₁.isSmoothEmbedding.isEmbedding.injective
        ((h₁ (stripParameter s)).choose_spec.trans ((hu _).trans hq.symm))
    ext v
    change v ∈ (mfderiv I₁ I j₁ (h₁ (stripParameter s)).choose).range ↔
      v ∈ (mfderiv I₁ I j₁ q).range
    rw [hc]

end Planes

/-! ## A smooth readout along a line of constant value and constant vertical derivative -/

/-- Along a straight feature line `t ↦ χ + t • τ` on which a smooth readout `Λ` has constant value and constant
vertical derivative near `t = 0`, the line derivative of `Λ` at `(χ, 0)` vanishes, and so does the first
vertical variation of that line derivative (symmetry of second derivatives). -/
theorem readout_line_vanish {X F V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Λ : X × F → V} (hΛ : ContDiff ℝ ∞ Λ) (χ τ : X)
    (hval : ∀ᶠ t in 𝓝 (0 : ℝ), Λ (χ + t • τ, 0) = Λ (χ, 0))
    (hfib : ∀ᶠ t in 𝓝 (0 : ℝ), fiberDerivative Λ (χ + t • τ, 0) = fiberDerivative Λ (χ, 0)) :
    fderiv ℝ Λ (χ, 0) (τ, 0) = 0 ∧
      HasFDerivAt (fun x : F ↦ fderiv ℝ Λ (χ, x) (τ, 0)) (0 : F →L[ℝ] V) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ ((χ + t • τ, (0 : F)) : X × F)) (τ, 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ χ + t • τ) τ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const τ).const_add χ
    exact h1.prodMk (hasDerivAt_const _ _)
  have hγ0 : ((χ, (0 : F)) : X × F) = (χ + (0 : ℝ) • τ, 0) := by simp
  have hd : ∀ p, DifferentiableAt ℝ Λ p := fun p ↦ hΛ.differentiable (by simp) p
  have hf : ContDiff ℝ ∞ (fderiv ℝ Λ) := (contDiff_infty_iff_fderiv.1 hΛ).2
  have hfd : ∀ p, DifferentiableAt ℝ (fderiv ℝ Λ) p := fun p ↦ hf.differentiable (by simp) p
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ ↦ Λ (χ + t • τ, 0)) (fderiv ℝ Λ (χ, 0) (τ, 0)) 0 :=
      (hd (χ, 0)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0
    have h2 : HasDerivAt (fun t : ℝ ↦ Λ (χ + t • τ, 0)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (Λ (χ, 0))).congr_of_eventuallyEq hval
    exact h1.unique h2
  · have hin : HasFDerivAt (fun x : F ↦ ((χ, x) : X × F)) (ContinuousLinearMap.inr ℝ X F) 0 :=
      hasFDerivAt_prodMk_right χ 0
    have hfx : HasFDerivAt (fun x : F ↦ fderiv ℝ Λ (χ, x))
        ((fderiv ℝ (fderiv ℝ Λ) (χ, 0)).comp (ContinuousLinearMap.inr ℝ X F)) 0 :=
      (hfd (χ, 0)).hasFDerivAt.comp 0 hin
    have hg := hfx.clm_apply (hasFDerivAt_const ((τ, 0) : X × F) (0 : F))
    refine hg.congr_fderiv ?_
    ext w
    have hsym := (hΛ.contDiffAt (x := ((χ, 0) : X × F))).isSymmSndFDerivAt (by simp)
    have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Λ (χ + t • τ, 0))
        (fderiv ℝ (fderiv ℝ Λ) (χ, 0) (τ, 0)) 0 :=
      (hfd (χ, 0)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0
    have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Λ (χ + t • τ, 0) (0, w))
        (fderiv ℝ (fderiv ℝ Λ) (χ, 0) (τ, 0) (0, w)) 0 := by
      simpa using h1.clm_apply (hasDerivAt_const (0 : ℝ) ((0, w) : X × F))
    have h3 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Λ (χ + t • τ, 0) (0, w)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (fderiv ℝ Λ (χ, 0) (0, w))).congr_of_eventuallyEq ?_
      filter_upwards [hfib] with t ht
      exact DFunLike.congr_fun ht w
    have h4 : fderiv ℝ (fderiv ℝ Λ) (χ, 0) (τ, 0) (0, w) = 0 := h2.unique h3
    have e : fderiv ℝ (fderiv ℝ Λ) (χ, 0) (0, w) (τ, 0) = 0 := by
      rw [hsym (0, w) (τ, 0)]
      exact h4
    simpa using e

/-! ## The centre symbol of a constant zero-H strip -/

section Symbol

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form}

/-- **Constant model.** Let `u` be a strip of a zero-Hamiltonian datum whose map is constant at `x₀`. Every original
weighted spatial section over the identity frame of `u` (any compact tube, any weight and planes) has the
translation-invariant end symbol: almost everywhere, `C.centreSymbol z q = q.2.1 + J(z.2, x₀) q.2.2`, where
`J(t, x₀) = familyEndWeightModel A x₀ t` is the physical complex structure of `A` at time `t` and the point `x₀`. -/
theorem centreSymbol_ae_of_constant (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    {x₀ : M} (hu : ∀ q, u.map q = x₀)
    {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map (constantFrame i u.map x₀ hu).matrix}
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (C : CobordismFixedBoundarySpatialSectionData (F := constantFrame i u.map x₀ hu) A T δ planes) :
    ∀ᵐ z ∂ν, ∀ q : E × E × E,
      C.centreSymbol z q = q.2.1 + familyEndWeightModel A x₀ z.2 q.2.2 := by
  classical
  let M₀ : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i x₀
  let Λ := T.smoothReadout
  let Jt := spatialAmbientStructure (⇑i) C.normalize A.complexStructure
  -- Every feature of the constant map lies on the line `t ↦ (t, i x₀, M₀)`.
  have hFeatQ (q : Square) : cobordismFixedBoundaryFeature i u.map
      (constantFrame i u.map x₀ hu).matrix q =
        ((q.2.val, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W) := by
    change ((q.2.val, (i (u.map q), M₀)) : CobordismFixedBoundaryFeatures E W) = _
    rw [hu q]
  -- The readout and its vertical derivative are constant along that line.
  have hLine (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Λ (((t, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W), 0) = i x₀ ∧
        fiberDerivative Λ (((t, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W), 0) = M₀ := by
    let q : Square := (chordStart, ⟨t, ht⟩)
    have hq : cobordismFixedBoundaryFeature i u.map (constantFrame i u.map x₀ hu).matrix q =
        ((t, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W) := hFeatQ q
    refine ⟨?_, ?_⟩
    · rw [← hq]
      exact (T.exact_readout q 0 (mem_ball_self T.radius_pos)).symm.trans
        (congrArg i ((T.center_eq q).trans (hu q)))
    · rw [← hq]
      exact T.center_deriv q
  -- The background on the closed strip.
  have hFeatW (w : Point) (hw : w ∈ closedStrip) :
      cobordismFixedBoundary_physicalFeatures i u.map (constantFrame i u.map x₀ hu).matrix w =
        ((w.2, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W) := by
    change cobordismFixedBoundaryFeature i u.map (constantFrame i u.map x₀ hu).matrix
      (stripParameter w.1, chordParameter w.2) = _
    rw [hFeatQ, show ((chordParameter w.2 : ChordInterval) : ℝ) = w.2 from
      congrArg Subtype.val (projIcc_of_mem zero_le_one hw)]
  have hFeat (z : Point) (hz : z ∈ closedStrip) :
      (C.background z).1 = ((z.2, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W) := by
    rw [C.background_exact z hz]
    exact hFeatW z hz
  -- Principal part: the physical end complex structure.
  have hK : ∀ᵐ z ∂ν, ∀ v, Jt (cobordismFixedBoundary_timedValue Λ (C.background z, 0))
      (fiberDerivative Λ ((C.background z).1, 0) v) =
        fiberDerivative Λ ((C.background z).1, 0) (familyEndWeightModel A x₀ z.2 v) := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz v
    have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
    obtain ⟨hV, hD⟩ := hLine z.2 hc
    have ht : cobordismFixedBoundary_timedValue Λ (C.background z, 0) = (z.2, i x₀) := by
      change ((C.background z).1.1, Λ ((C.background z).1, 0)) = _
      rw [hFeat z hc, hV]
    rw [ht, hFeat z hc, hD]
    have h1 := spatialAmbientStructure_apply_inclusion (⇑i) C.normalize A.complexStructure C.O_open
      i.contMDiff C.normalize_smooth (fun x _ ↦ C.ambientInclusion (mem_range_self x))
      C.normalize_left z.2 x₀ v
    have h2 : familyEndWeightModel A x₀ z.2 v = A.complexStructure.tangentEndomorphism (z.2, x₀) v := by
      change (A.complexStructure.freezeSmooth z.2).almostComplexStructureAt x₀ v = _
      rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      change ((A.complexStructure.freezeSmooth z.2).toEndomorphism x₀) v = _
      rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
      exact A.complexStructure.freeze_apply z.2 x₀ v
    rw [h2]
    exact h1
  -- Zeroth-order part: its derivative vanishes.
  have hL : ∀ᵐ z ∂ν, HasFDerivAt
      (cobordismFixedBoundary_ambientZerothResidual Λ Jt (C.background z))
      ((fiberDerivative Λ ((C.background z).1, 0)).comp (0 : E →L[ℝ] E)) 0 := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    rw [ContinuousLinearMap.comp_zero]
    have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
    have hn : closedStrip ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
        (fun _ hw ↦ Ioo_subset_Icc_self hw)
    -- the jet of the background
    have hEv : cobordismFixedBoundary_physicalFeatures i u.map (constantFrame i u.map x₀ hu).matrix
        =ᶠ[𝓝 z] fun w : Point ↦ ((w.2, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W) := by
      filter_upwards [hn] with w hw
      exact hFeatW w hw
    have hLin : HasFDerivAt (fun w : Point ↦ ((w.2, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Point →L[ℝ] (W × (E →L[ℝ] W)))) z :=
      hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _)
    have hJet : (C.background z).2 =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Point →L[ℝ] (W × (E →L[ℝ] W))) := by
      rw [C.background_exact z hc]
      change fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i u.map
        (constantFrame i u.map x₀ hu).matrix) closedStrip z = _
      rw [fderivWithin_of_mem_nhds hn, hEv.fderiv_eq, hLin.fderiv]
    -- the residual as a function of the displacement
    have hfun : cobordismFixedBoundary_ambientZerothResidual Λ Jt (C.background z) =
        fun x : E ↦ Jt (z.2, Λ (((z.2, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W), x))
          (fderiv ℝ Λ (((z.2, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W), x)
            (((1 : ℝ), (0 : W × (E →L[ℝ] W))), (0 : E))) := by
      funext x
      simp only [cobordismFixedBoundary_ambientZerothResidual, cobordismFixedBoundary_horizontal,
        cobordismFixedBoundary_timedValue, cobordismFixedBoundary_valueFeature]
      rw [hFeat z hc, hJet]
      simp
      exact map_zero _
    rw [hfun]
    -- the constant line through the background feature
    have hz2 : z.2 ∈ Ioo (0 : ℝ) 1 := hz
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), z.2 + t ∈ Icc (0 : ℝ) 1 := by
      have hT : Tendsto (fun t : ℝ ↦ z.2 + t) (𝓝 0) (𝓝 z.2) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add z.2
      exact hT.eventually (Icc_mem_nhds hz2.1 hz2.2)
    have hshift (t : ℝ) : (((z.2, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W) +
        t • (((1 : ℝ), (0 : W × (E →L[ℝ] W))) : CobordismFixedBoundaryFeatures E W)) =
          ((z.2 + t, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W) := by
      simp
    obtain ⟨h0, hg⟩ := readout_line_vanish T.readout_smooth
      (((z.2, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W))
      (((1 : ℝ), (0 : W × (E →L[ℝ] W))) : CobordismFixedBoundaryFeatures E W)
      (by
        filter_upwards [hnear] with t ht
        rw [hshift t]
        exact (hLine _ ht).1.trans (hLine z.2 hc).1.symm)
      (by
        filter_upwards [hnear] with t ht
        rw [hshift t]
        exact (hLine _ ht).2.trans (hLine z.2 hc).2.symm)
    -- the ambient structure is smooth near the actual centre value
    have hJs := contDiffOn_spatialAmbientStructure (⇑i) C.normalize A.complexStructure C.O_open
      i.contMDiff C.normalize_smooth
    have hmem : ((z.2, Λ (((z.2, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W), 0)) : ℝ × W) ∈
        (univ : Set ℝ) ×ˢ C.O := by
      refine ⟨mem_univ _, ?_⟩
      rw [(hLine z.2 hc).1]
      exact C.ambientInclusion (mem_range_self x₀)
    have hJd : DifferentiableAt ℝ Jt
        (z.2, Λ (((z.2, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W), 0)) :=
      (hJs.contDiffAt ((isOpen_univ.prod C.O_open).mem_nhds hmem)).differentiableAt (by simp)
    have hin : DifferentiableAt ℝ (fun x : E ↦
        ((z.2, Λ (((z.2, (i x₀, M₀)) : CobordismFixedBoundaryFeatures E W), x)) : ℝ × W)) 0 :=
      (differentiableAt_const _).prodMk
        ((T.readout_smooth.differentiable (by simp)).comp
          ((differentiable_const _).prodMk differentiable_id) 0)
    refine ((hJd.comp (0 : E) hin).hasFDerivAt.clm_apply hg).congr_fderiv ?_
    rw [h0]
    simp
  have hc := C.centreSymbol_ae_of_strip u rfl hZero (fun z ↦ familyEndWeightModel A x₀ z.2)
    (fun _ ↦ 0) hK hL
  filter_upwards [hc] with z hz q
  rw [hz]
  simp

end Symbol

end JainFirst.Unconditional.CylindricalRegularity.Stationary
