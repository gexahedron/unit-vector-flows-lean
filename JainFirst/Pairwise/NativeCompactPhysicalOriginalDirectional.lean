module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactActual
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame

/-!
Directional Fredholmness of the supplied original compact physical chart.
The physical Hamiltonian and the true limiting zeroth coefficient are retained.
The actual and limiting potentials receive the same scalar shift; no vanishing
end potential, new original weight, or replacement chart is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

section ActualDirectionalCore

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Endo" => E →L[ℝ] E
local notation "RawJet" => E × E × E
local notation "Symbol" => Lp (RawJet →L[ℝ] E) ∞
  (volume.restrict Floer.openStrip : Measure Point)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "tail" p => ite (p = true) (atTop : Filter ℝ) atBot
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/- The physical normalization permits every slope in the original closed
spectral window, with the actual Hamiltonian potential left in the symbol. -/
omit [ProperSpace E] in
private theorem actualNormalizedEnd_directional
    {P₀ P₁ : Submodule ℝ E} {Jp Zp : ℝ → Endo}
    (F : NormalizedEndAttachment δ P₀ P₁ Jp Zp)
    (hJp : ContDiffOn ℝ ∞ Jp Width)
    (B : Symbol)
    (hB : ∀ᵐ z ∂ν, ∀ q : RawJet,
      B z q = q.2.1 + Jp z.2 q.2.2 + Zp z.2 q.1)
    (a : ℝ) (ha : |a| ≤ δ) :
    (stripJetOperator 0 (fun b (_ : ℝ) ↦ if b = true then P₁ else P₀) 4
      (stripDirectionalSymbol B a)).IsInvertible := by
  have hJs := contDiffOn_normalizedACS_of_actualGauge F.J Jp F.gauge hJp
    F.gauge_smooth F.inverse_smooth F.principal_intertwines
  exact signedPhysicalEnd_isInvertible_of_exactNormalizedChord
    F.form F.J F.J_compatible F.J_continuous hJs F.Q₀_lag F.Q₁_lag
    (F.transverse a (ha.trans_lt F.retained_lt_gap)) F.gauge
    F.gauge_smooth F.inverse_smooth F.gauge_lower F.gauge_upper
    F.inverse_lower F.inverse_upper Jp Zp F.principal_intertwines
    F.potential_cancels B hB

/- A derived actual-coefficient bridge. Its endpoint inputs are the physical
normalizations built by the original compact constructor, not an assumed
Fredholm or inverse conclusion. Both endpoint symbols are fixed before a. -/
private theorem actualNormalizedEnds_directional_rightInverse
    {S : SpatialStripTube I (M := M) δ planes}
    {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
    {a₀ : HilbertParameters}
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (hω : form.IsNondegenerate) {r : ℝ} (hr : 0 < r)
    (hJ : ∀ z ∈ Floer.closedStrip, C.statePrincipal z =
      S.continuationPrincipalInFrame (family.data a₀) z 0)
    (hLag : ∀ b s,
      (continuationActualForm S hω (s, if b = true then (1 : ℝ) else 0))
        .IsLagrangian (planes b s))
    (β : Bool → ℝ → Z)
    (hβ : ∀ p, ContDiffOn ℝ ∞ (β p) Width)
    (hTail : ∀ p, ∃ B ≥ 0, ∀ᶠ s in tail p, ∀ t ∈ Width,
      ‖C.background (s,t) - β p t‖ ≤ B * Real.exp (-r * |s|))
    (Proj : Bool → ℝ → Endo) (ProjEnd : Bool → Bool → Endo)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hP : ∀ b s, (Proj b s).range = planes b s)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hQi : ∀ p b v, ProjEnd p b (ProjEnd p b v) = ProjEnd p b v)
    (hRate : ∀ p b, ∃ A > (0 : ℝ), ∀ᶠ s in tail p,
      ‖Proj b s - ProjEnd p b‖ + ‖deriv (Proj b) s‖ ≤
        A * Real.exp (-r * |s|))
    (hEnd : ∀ p,
      NormalizedEndAttachment δ (ProjEnd p false).range (ProjEnd p true).range
        (fun t ↦ C.principal (a₀, β p t, 0))
        (fun t ↦ fderiv ℝ (fun x : E ↦ C.zeroth (a₀, β p t, x)) 0))
    (hOnto : Surjective L) :
    ∃ M₀ : Symbol,
      (∀ᵐ z ∂ν, ∀ q : RawJet,
        M₀ z q = q.2.1 + C.statePrincipal z q.2.2 + C.statePotential z q.1) ∧
      stripJetOperator δ planes 4 M₀ = L ∧
      (∀ᵐ z ∂ν, ∀ v : E, M₀ z (0,v,0) = v) ∧
      ∀ a, |a| ≤ δ →
        (stripJetOperator 0 planes 4 (stripDirectionalSymbol M₀ a)).IsFredholm ∧
        ∃ R : StripLp (E := E) 4 →L[ℝ] StripW1p 0 planes 4,
          (stripJetOperator 0 planes 4 (stripDirectionalSymbol M₀ a)).comp R =
            ContinuousLinearMap.id ℝ _ := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let J := continuationActualPrincipal S (family.data a₀)
  let σ := continuationActualForm S hω
  let Jp := stripAlmostComplexPrincipal J
  have hJp (z : Point) (hz : z ∈ Floer.closedStrip) :
      C.statePrincipal z = Jp z := hJ z hz
  have hJs : ContDiffOn ℝ ∞ Jp Floer.closedStrip :=
    C.statePrincipal_smooth.congr (fun z hz ↦ (hJp z hz).symm)
  have hJc : ContinuousOn Jp Floer.openStrip :=
    hJs.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hComp (z : Point) : (σ z).Compatible (J z) :=
    continuationActualPrincipal_compatible S (family.data a₀) hω z
  obtain ⟨c,hCore⟩ := exists_continuation_coreModel_of_one_actual_plane
    (σ (0,0)) (J (0,0)) (planes false 0) (hComp (0,0)) (hLag false 0)
  obtain ⟨M₀,hM₀,hLit⟩ := C.exists_exactStateOperator
  obtain ⟨Jmax,Zmax,hJm,hZm,hBounds⟩ := C.exists_stateCoefficient_bound
  have hJb : ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖Jp z‖ ≤ B := by
    refine ⟨Jmax,hJm,fun z hz ↦ ?_⟩
    rw [← hJp z (Ioo_subset_Icc_self hz)]
    exact (hBounds z).1
  have hLong : ∀ᵐ z ∂ν, ∀ v : E, M₀ z (0,v,0) = v := by
    filter_upwards [hM₀] with z hz v
    simp only [hz, map_zero, add_zero]
  have hActual : ∀ᵐ z ∂ν, ∀ q : RawJet,
      M₀ z q = q.2.1 + Jp z q.2.2 + C.statePotential z q.1 := by
    filter_upwards [hM₀, Floer.openStrip_ae] with z hz hzo q
    rw [hz, hJp z (Ioo_subset_Icc_self hzo)]
  let Jend (p : Bool) (t : ℝ) : Endo := C.principal (a₀,β p t,0)
  let Zend (p : Bool) (t : ℝ) : Endo :=
    fderiv ℝ (fun x : E ↦ C.zeroth (a₀,β p t,x)) 0
  let Q (p b : Bool) (_ : ℝ) := (ProjEnd p b).range
  choose Bt hBt ht using hTail
  have hReference (p : Bool) := C.exactTimeReference p (β p) (hβ p)
    (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr p) (hBt p) (ht p)
  have hJend (p : Bool) : ContDiffOn ℝ ∞ (Jend p) Width :=
    (hReference p).1
  have hZend (p : Bool) : ContDiffOn ℝ ∞ (Zend p) Width :=
    (hReference p).2.1
  choose A hA hCoeff using fun p ↦ (hReference p).2.2.1
  choose B Jb Zb hJbEnd hZbEnd hBoundsEnd hB using fun p ↦
    (hReference p).2.2.2
  have hEndInv (p : Bool) (a : ℝ) (ha : |a| ≤ δ) :
      (stripJetOperator 0 (Q p) 4 (stripDirectionalSymbol (B p) a)).IsInvertible := by
    have hQ : (fun b (_ : ℝ) ↦
        if b = true then (ProjEnd p true).range else (ProjEnd p false).range) = Q p := by
      funext b s
      cases b <;> rfl
    rw [← hQ]
    exact actualNormalizedEnd_directional (hEnd p) (hJend p) (B p) (hB p) a ha
  have hShiftZero (B₀ : Symbol) : stripDirectionalSymbol B₀ 0 = B₀ := by
    apply Lp.ext
    filter_upwards [stripDirectionalSymbol_ae B₀ 0] with z hz
    apply ContinuousLinearMap.ext
    intro q
    simpa only [zero_smul, sub_zero] using hz q
  refine ⟨M₀,hM₀,hLit,hLong,?_⟩
  intro a ha
  let Sa (z : Point) : Endo := C.statePotential z - a • ContinuousLinearMap.id ℝ E
  let Za (p : Bool) (z : Point) : Endo := Zend p z.2 - a • ContinuousLinearMap.id ℝ E
  have hScalar : ‖a • ContinuousLinearMap.id ℝ E‖ ≤ |a| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have hSa : ContinuousOn Sa Floer.closedStrip :=
    C.statePotential_smooth.continuousOn.sub continuousOn_const
  have hSab : ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖Sa z‖ ≤ B :=
    ⟨Zmax + |a|,add_nonneg hZm (abs_nonneg _),fun z _ ↦
      (norm_sub_le _ _).trans (add_le_add (hBounds z).2 hScalar)⟩
  have hShifted : ∀ᵐ z ∂ν, ∀ q : RawJet,
      stripDirectionalSymbol M₀ a z q =
        q.2.1 + Jp z q.2.2 + Sa z q.1 := by
    filter_upwards [stripDirectionalSymbol_ae M₀ a,hActual] with z hn ho q
    rw [hn,ho]
    simp only [Sa,sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply]
    abel
  have hWidth : MapsTo (Prod.snd : Point → ℝ) Floer.openStrip Width :=
    fun _ hz ↦ Ioo_subset_Icc_self hz
  have hEnds (p : Bool) :
      ∃ F : SignedContinuationTimeEndFrame p (if p then (0 : ℝ) else -0) r planes Jp,
        ∃ D ≥ (0 : ℝ), ∀ z ∈
          ({z | F.depth < signedStripTailLength (!p) z} ∩ Floer.openStrip),
          ‖stripFibreCRCorrection F.intoModel F.principal Sa F.potential z‖ ≤
            D * Real.exp (-r * |z.1|) ∧
          ‖stripFibreCRCorrection F.outOfModel Jp F.potential Sa z‖ ≤
            D * Real.exp (-r * |z.1|) := by
    have hJec : ContinuousOn (Jend p ∘ Prod.snd) Floer.openStrip :=
      (hJend p).continuousOn.comp continuous_snd.continuousOn hWidth
    have hZac : ContinuousOn (Za p) Floer.openStrip :=
      ((hZend p).continuousOn.comp continuous_snd.continuousOn hWidth).sub continuousOn_const
    have hZab : ∃ D ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖Za p z‖ ≤ D :=
      ⟨Zb p + |a|,add_nonneg (hZbEnd p) (abs_nonneg _),fun z hz ↦
        (norm_sub_le _ _).trans
          (add_le_add (hBoundsEnd p z.2 (hWidth hz)).2 hScalar)⟩
    have hClose (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in tail p,
        ∀ t ∈ Ioo (0 : ℝ) 1, ‖Jp (s,t) - Jend p t‖ ≤ ε := by
      have hSmall := (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr p).const_mul (A p)
      rw [mul_zero] at hSmall
      filter_upwards [hCoeff p,hSmall.eventually (Iic_mem_nhds hε)]
        with s hs he t ht
      rw [← hJp (s,t) (Ioo_subset_Icc_self ht)]
      exact ((le_add_of_nonneg_right (norm_nonneg _)).trans
        (hs t (Ioo_subset_Icc_self ht))).trans he
    -- The true end potential is retained. The identical scalar shift cancels
    -- from its difference with the actual potential.
    have hDifference : ∀ᶠ s in tail p, ∀ t ∈ Ioo (0 : ℝ) 1,
        ‖Sa (s,t) - Za p (s,t)‖ ≤ A p * Real.exp (-r * |s|) := by
      filter_upwards [hCoeff p] with s hs t ht
      have hCancel : Sa (s,t) - Za p (s,t) =
          C.statePotential (s,t) - Zend p t := by
        dsimp only [Sa,Za]
        abel
      rw [hCancel]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans
        (hs t (Ioo_subset_Icc_self ht))
    obtain ⟨depth,hDepth⟩ :=
      exists_cobordismFixedBoundary_depth_of_eventually p _ hDifference
    let Ba := stripDirectionalSymbol (B p) a
    have hBa : ∀ᵐ z ∂ν, ∀ q : RawJet,
        Ba z q = q.2.1 + Jend p z.2 q.2.2 + Za p z q.1 := by
      filter_upwards [stripDirectionalSymbol_ae (B p) a,hB p] with z hn ho q
      change stripDirectionalSymbol (B p) a z q = _
      rw [hn,ho]
      simp only [Za,sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply]
      abel
    have hBaInv : (stripJetOperator 0 (Q p) 4
        (stripDirectionalSymbol Ba (if p then (0 : ℝ) else -0))).IsInvertible := by
      simp only [neg_zero,ite_self,hShiftZero]
      exact hEndInv p a ha
    obtain ⟨F,_,hFZ,hFdepth⟩ := exists_signedContinuationTimeEndFrame
      p (if p then (0 : ℝ) else -0) depth hr planes (Q p) Jp
      (Jend p ∘ Prod.snd) (Za p) Proj (ProjEnd p)
      hP (fun _ _ ↦ rfl) hPi (hQi p) hProj (hRate p) hJc hJec hZac
      hJb ⟨Jb p,hJbEnd p,fun z hz ↦ (hBoundsEnd p z.2 (hWidth hz)).1⟩
      hClose Ba hBa hBaInv
    have hFZb : ∃ D ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖F.potential z‖ ≤ D := by
      rw [hFZ]
      exact hZab
    refine ⟨F,F.covariantDefect_of_actualPotential Sa hJb hSab hFZb (hA p) ?_⟩
    intro z hz
    rw [hFZ]
    exact hDepth z (hFdepth.trans_lt hz.1) z.2 hz.2
  choose F D hD hCov using hEnds
  have hFred := continuation_isFredholm_of_exactSignedFrames
    0 le_rfl c σ planes J Sa hJs (fun z _ ↦ hComp z) hLag
    Proj hProj hP (stripDirectionalSymbol M₀ a) hShifted hJb hSa hSab hr
    F (fun p ↦ ⟨D p,hD p,hCov p⟩) hCore
  have hOntoSymbol : Surjective (stripJetOperator δ planes 4 M₀) := by
    rw [hLit]
    exact hOnto
  exact ⟨hFred,exists_stripDirectional_rightInverse δ a ha planes 4 (by norm_num)
    M₀ hLong hFred hOntoSymbol⟩

end ActualDirectionalCore

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => D → R²
local notation "A" => D → Vec3
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "CompactFeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => ℝ × CompactFeatureBase
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance compactOriginalDirectionalCompactOneEndBaseNormedGroup : NormedAddCommGroup CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance compactOriginalDirectionalCompactOneEndBaseNormedSpace : NormedSpace ℝ CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance compactOriginalDirectionalCompactOneEndFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance compactOriginalDirectionalCompactOneEndJetDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance compactOriginalDirectionalCompactOneEndJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

-- Use the same concrete normed feature-jet spaces as the retained producer,
-- so typeclass search does not unfold the dependent section repeatedly.
set_option synthInstance.maxHeartbeats 160000 in
local instance compactOriginalDirectionalContinuationEndFeatureJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod

local instance compactOriginalDirectionalContinuationEndFeatureJetProper : ProperSpace Jet :=
  FiniteDimensional.proper ℝ Jet
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" p => ite (p = true) chordFinish chordStart
local notation "tail" p => ite (p = true) (atTop : Filter ℝ) atBot
local notation "Sclosed" => Floer.closedStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O K : Set (D → UnitSphere)}

/-- The same supplied compact physical chart has a directional Fredholm
operator and bounded right inverse throughout its original spectral window.
The original weighted derivative is assumed onto as the given component's
regularity property; its symbol, planes, potential, and weight are retained. -/
theorem actualCompactRetainedChart_directional_rightInverse
    (hω : form.IsSymplectic) (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (input : HamiltonianChord Pplus (range j₀) (range j₁))
    (output : HamiltonianChord Pminus (range j₀) (range j₁))
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ)
    {planes : Bool → ℝ → Submodule ℝ Fibre} (S : SpatialStripTube I (M := Target) δ planes)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4}
    (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (Ft : StripProductTransport u.map)
    (hCert : ∀ k, SphereStripCertifiedTails (stripSphereCoordinate u.map k) (Ft.coords k).matrix)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u.map
      (continuationRetainedCertFrameSphereProduct u.map Ft).matrix)
    (l : C(ChordInterval,ℝ)) (hl : ∀ s, l (stripParameter s) = continuationBoundedLength 1 s)
    (hSides : ∀ b ∈ S.region, ∀ s, S.map b (stripParameter s,chordStart) ∈ range j₀ ∧
      S.map b (stripParameter s,chordFinish) ∈ range j₁)
    (hSide₀ : ∀ b ∈ S.core, ∀ s v, S.frame b (s,0) v ∈ planes false s ↔
      (cobordismFixedBoundary_embeddingBrane j₀).TangentAt (stripMap (S.map b) (s,0)) v)
    (hSide₁ : ∀ b ∈ S.core, ∀ s v, S.frame b (s,1) v ∈ planes true s ↔
      (cobordismFixedBoundary_embeddingBrane j₁).TangentAt (stripMap (S.map b) (s,1)) v)
    (hOnto : Surjective L) :
    let F := continuationRetainedCertFrameSphereProduct u.map Ft
    let ell : C(Square, ℝ) := ⟨l ∘ Prod.fst,l.continuous.comp continuous_fst⟩
    let χ := stripMap (ell.prodMk (cobordismFixedBoundaryFeature incl u.map F.matrix))
    planes = cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper →
    (∀ z ∈ Sclosed, C.background z = (χ z, fderivWithin ℝ χ Sclosed z)) →
    (∀ z ∈ Sclosed, ∀ x ∈ ball (0 : Fibre) S.radius, T.smoothReadout ((χ z).2,x) = incl (S.tube (z,x))) →
    ∃ M₀ : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞
        (volume.restrict Floer.openStrip : Measure Point),
      (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point), ∀ q : Fibre × Fibre × Fibre,
        M₀ z q = q.2.1 + C.statePrincipal z q.2.2 + C.statePotential z q.1) ∧
      stripJetOperator δ planes 4 M₀ = L ∧
      (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point), ∀ v : Fibre,
        M₀ z (0,v,0) = v) ∧
      ∀ a, |a| ≤ δ →
        (stripJetOperator 0 planes 4 (stripDirectionalSymbol M₀ a)).IsFredholm ∧
        ∃ R : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 planes 4,
          (stripJetOperator 0 planes 4 (stripDirectionalSymbol M₀ a)).comp R =
            ContinuousLinearMap.id ℝ _ := by
  dsimp only
  intro hPlanes hbg hRead
  obtain ⟨r,hr,_,hPlus,hMinus⟩ := continuationCommonDecayRate_of_fullEndJets hEnd
  let F := continuationRetainedCertFrameSphereProduct u.map Ft
  let β (p : Bool) := closedFrozenFeatureJet (compactContinuationFrozenFeature incl u.map F.matrix (!p))
  let ell : C(Square, ℝ) := ⟨l ∘ Prod.fst,l.continuous.comp continuous_fst⟩
  let χ := stripMap (ell.prodMk (cobordismFixedBoundaryFeature incl u.map F.matrix))
  let q (p : Feature × Fibre) := T.smoothReadout (p.1.2,p.2)
  let lower := cobordismFixedBoundary_embeddingBrane j₀
  let upper := cobordismFixedBoundary_embeddingBrane j₁
  have hStart : chordParameter (0 : ℝ) = chordStart :=
    projIcc_of_mem zero_le_one chordStart.property
  have hFinish : chordParameter (1 : ℝ) = chordFinish :=
    projIcc_of_mem zero_le_one chordFinish.property
  have hLag (b : Bool) (s : ℝ) :
      (continuationActualForm S hω.isNondegenerate (s, if b = true then (1 : ℝ) else 0)).IsLagrangian (planes b s) := by
    cases b
    · have hAt : stripMap (S.map 0) (s,0) ∈ lower.support := by
        change S.map 0 (stripParameter s,chordParameter 0) ∈ range j₀
        rw [hStart]
        exact (hSides 0 S.zero_mem_region s).1
      exact continuationActualForm_trace_of_selectedSide S hω.isNondegenerate lower hLag₀ false s hAt
        (hSide₀ 0 S.zero_mem_core s)
    · have hAt : stripMap (S.map 0) (s,1) ∈ upper.support := by
        change S.map 0 (stripParameter s,chordParameter 1) ∈ range j₁
        rw [hFinish]
        exact (hSides 0 S.zero_mem_region s).2
      exact continuationActualForm_trace_of_selectedSide S hω.isNondegenerate upper hLag₁ true s hAt
        (hSide₁ 0 S.zero_mem_core s)
  have hAmbient (p : Bool) :
      ContDiffOn ℝ ∞ (fun z : Point ↦ incl (u.map (face p,chordParameter z.2))) Sclosed ∧
      FullChordJet (incl ∘ stripMap u.map) (fun z : Point ↦ incl (u.map (face p,chordParameter z.2))) (tail p)
        (fun s ↦ Real.exp (-r * |s|)) := by
    cases p
    · let g (z : Point) := output.val (chordParameter z.2)
      have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ g Sclosed :=
        output.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      have hs : ContDiffOn ℝ ∞ (incl ∘ g) Sclosed := ((incl).contMDiff.comp_contMDiffOn hg).contDiffOn
      have he : (fun z : Point ↦ incl (u.map (face false,chordParameter z.2))) = incl ∘ g :=
        funext fun z ↦ congrArg incl (u.atOutput (chordParameter z.2))
      rw [he]
      exact ⟨hs,fullChordJet_of_endJets u true output.val hMinus incl (incl).contMDiff hs⟩
    · let g (z : Point) := input.val (chordParameter z.2)
      have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ g Sclosed :=
        input.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      have hs : ContDiffOn ℝ ∞ (incl ∘ g) Sclosed := ((incl).contMDiff.comp_contMDiffOn hg).contDiffOn
      have he : (fun z : Point ↦ incl (u.map (face true,chordParameter z.2))) = incl ∘ g :=
        funext fun z ↦ congrArg incl (u.atInput (chordParameter z.2))
      rw [he]
      exact ⟨hs,fullChordJet_of_endJets u false input.val hPlus incl (incl).contMDiff hs⟩
  have hMatrices (p : Bool) :
      ContDiffOn ℝ ∞ (fun z : Point ↦ F.matrix (face p,chordParameter z.2)) Sclosed ∧
      FullChordJet (stripMap F.matrix) (fun z : Point ↦ F.matrix (face p,chordParameter z.2)) (tail p)
        (fun s ↦ Real.exp (-r * |s|)) := by
    cases p
    · have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ (fun z : Point ↦ output.val (chordParameter z.2)) Sclosed :=
        output.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      exact (compactRetainedFrameJet_of_nativeEnd u true output.val hMinus hg u.atOutput Ft hCert)
    · have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ (fun z : Point ↦ input.val (chordParameter z.2)) Sclosed :=
        input.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      exact (compactRetainedFrameJet_of_nativeEnd u false input.val hPlus hg u.atInput Ft hCert)
  obtain ⟨P,Q,hP,hPrange,hPi,hQrange,hQi,hRate⟩ :=
    exists_continuationActualTracePair incl j₀ j₁ u.map F u.atLower u.atUpper u.smooth
      (fun p ↦ (hAmbient p).1) (fun p ↦ (hMatrices p).1) (fun p ↦ (hAmbient p).2) (fun p ↦ (hMatrices p).2)
  have hPexact (b : Bool) (s : ℝ) : (P b s).range = planes b s := (hPrange b s).trans
    (congrArg (fun q : Bool → ℝ → Submodule ℝ Fibre ↦ q b s) hPlanes.symm)
  have hT₀ (p : Bool) (w : Fibre) : w ∈ (Q p false).range ↔
      lower.TangentAt (u.map (face p,chordStart)) (F.frame (face p,chordStart) w) :=
    terminalRange_iff_originalEmbeddedTangent j₀ _ _ (u.atLower (face p)).choose_spec _ _ (hQrange p false) w
  have hT₁ (p : Bool) (w : Fibre) : w ∈ (Q p true).range ↔
      upper.TangentAt (u.map (face p,chordFinish)) (F.frame (face p,chordFinish) w) :=
    terminalRange_iff_originalEmbeddedTangent j₁ _ _ (u.atUpper (face p)).choose_spec _ _ (hQrange p true) w
  let _ : Nonempty Target := ⟨u.map (chordStart,chordStart)⟩
  obtain ⟨U,hU,hiU,_,norm,hN,hleft⟩ := (incl).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let ψMinus := extChartPartialDiffeomorph I ∞ (output.val chordStart)
  let ψPlus := extChartPartialDiffeomorph I ∞ (input.val chordStart)
  have hψMinus : output.val chordStart ∈ ψMinus.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ _).2 BoundarylessManifold.isInteriorPoint
  have hψPlus : input.val chordStart ∈ ψPlus.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ _).2 BoundarylessManifold.isInteriorPoint
  have hQneg₀ (w : Fibre) : w ∈ (Q false false).range ↔ lower.TangentAt (output.val (chordParameter 0))
      (F.frame (chordStart,chordParameter 0) w) := by
    rw [hStart]
    exact (hT₀ false w).trans
      (congrArg (fun y : Target ↦ lower.TangentAt y (show Fibre from F.frame (chordStart,chordStart) w))
        (u.atOutput chordStart)).to_iff
  have hQneg₁ (w : Fibre) : w ∈ (Q false true).range ↔ upper.TangentAt (output.val (chordParameter 1))
      (F.frame (chordStart,chordParameter 1) w) := by
    rw [hFinish]
    exact (hT₁ false w).trans
      (congrArg (fun y : Target ↦ upper.TangentAt y (show Fibre from F.frame (chordStart,chordFinish) w))
        (u.atOutput chordFinish)).to_iff
  have hQpos₀ (w : Fibre) : w ∈ (Q true false).range ↔ lower.TangentAt (input.val (chordParameter 0))
      (F.frame (chordFinish,chordParameter 0) w) := by
    rw [hStart]
    exact (hT₀ true w).trans
      (congrArg (fun y : Target ↦ lower.TangentAt y (show Fibre from F.frame (chordFinish,chordStart) w))
        (u.atInput chordStart)).to_iff
  have hQpos₁ (w : Fibre) : w ∈ (Q true true).range ↔ upper.TangentAt (input.val (chordParameter 1))
      (F.frame (chordFinish,chordParameter 1) w) := by
    rw [hFinish]
    exact (hT₁ true w).trans
      (congrArg (fun y : Target ↦ upper.TangentAt y (show Fibre from F.frame (chordFinish,chordFinish) w))
        (u.atInput chordFinish)).to_iff
  have hNeg : CompactRetainedEnd.SignedResult C false r (Q false false).range (Q false true).range (β false) :=
    exactCompactOneEnd hω C j₀ j₁ u Ft hCert T l hl true rfl output u.atOutput hr hMinus
    lower upper hLag₀ hLag₁ (by rw [hStart]; change output.val chordStart ∈ range j₀; exact output.property.1)
    (by rw [hFinish]; change output.val chordFinish ∈ range j₁; exact output.property.2.1) hWeightMinus.2 hSpecMinus norm hU hN
    (fun _ _ ↦ hiU (mem_range_self _)) hleft ψMinus hψMinus _ _ hQneg₀ hQneg₁ hbg hRead
  have hPos : CompactRetainedEnd.SignedResult C true r (Q true false).range (Q true true).range (β true) :=
    exactCompactOneEnd hω C j₀ j₁ u Ft hCert T l hl false rfl input u.atInput hr hPlus
    lower upper hLag₀ hLag₁ (by rw [hStart]; change input.val chordStart ∈ range j₀; exact input.property.1)
    (by rw [hFinish]; change input.val chordFinish ∈ range j₁; exact input.property.2.1) hWeightPlus.2 hSpecPlus norm hU hN
    (fun _ _ ↦ hiU (mem_range_self _)) hleft ψPlus hψPlus _ _ hQpos₀ hQpos₁ hbg hRead
  have hgMinus : ContMDiffOn 𝓘(ℝ,Point) I ∞ (fun z : Point ↦ output.val (chordParameter z.2)) Sclosed :=
    output.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  have hχ : ContDiffOn ℝ ∞ χ Sclosed :=
    (compactRetainedEndFeatureData_of_frameJet u F l hl true output.val hMinus hgMinus
      u.atOutput (hMatrices false).1 (hMatrices false).2).actual_smooth
  have hq : ContDiff ℝ ∞ q := (compactFrozenReadoutGeometry incl j₀ j₁ u.map F T true).1
  have hJp := C.statePrincipal_eq_native_on_closedStrip S family a₀ incl χ hχ q hq hRead
  have hBs (p : Bool) : ContDiffOn ℝ ∞ (β p) Width := by
    cases p
    · exact hNeg.1
    · exact hPos.1
  have hTs (p : Bool) : ∃ B ≥ 0, ∀ᶠ s in tail p, ∀ t ∈ Width,
      ‖C.background (s,t) - β p t‖ ≤ B * Real.exp (-r * |s|) := by
    cases p
    · exact hNeg.2.1
    · exact hPos.2.1
  have hEnds (p : Bool) : Nonempty (NormalizedEndAttachment δ (Q p false).range (Q p true).range
      (fun t ↦ C.principal (a₀, β p t,0)) (fun t ↦ fderiv ℝ (fun x : Fibre ↦ C.zeroth (a₀, β p t,x)) 0)) := by
    cases p
    · exact hNeg.2.2
    · exact hPos.2.2
  classical
  exact actualNormalizedEnds_directional_rightInverse C hω.isNondegenerate hr hJp hLag
    β hBs hTs P Q hP hPexact hPi hQi hRate (fun p ↦ Classical.choice (hEnds p)) hOnto

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
