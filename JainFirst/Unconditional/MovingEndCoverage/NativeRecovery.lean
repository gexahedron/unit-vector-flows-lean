module

public import JainFirst.Unconditional.MovingEndCoverage.WeakEquation
public import JainFirst.Unconditional.MovingEndCoverage.Jets
public import JainFirst.Unconditional.MovingEndFrames.Increment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRecovery
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
import all JainFirst.Floer.ContinuationCore
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections

/-! Recover the native strip of the one already chosen moving-end correction.
The two signs enter only through their exact preglue exteriors and full labels.
No centered state-index mark or continuity of a chosen tail is asserted. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames JainFirst.Unconditional.MovingEndCoverage
open JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationNearbyCoordinates
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance sameQNativeLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance sameQNativeFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (T₀ δ : ℝ)
variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
local notation "Datum" T:max => translatedData Kplus Kminus bplus bminus T c


open NativeRelativeContinuationMoving

set_option quotPrecheck false

local notation "Lower" T:max => (fun q ↦ cobordismFixedBoundaryLower (profile W forward T q) K₀)
local notation "Upper" => (fun _ : ChordInterval ↦ range j₁)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)
local notation "Lon" q:max => MemLp (fun z ↦ fderiv ℝ (incl ∘ stripMap q) z ds) 2 ν
local notation "Retained" => EndFamilyAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c
local notation "Equation" B:max P:max =>
  EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P

/-- A smooth preglue need not solve the equation on its seam. Each literal
exterior has an integrable longitudinal jet after subtracting its own
complete time-only chord. The compact region supplies no uniform norm. -/
private theorem signed_preglue_longitudinal_two
    {D₁ D₂ : ContinuationData form} {lo₁ hi₁ lo₂ hi₂ : ChordInterval → Set Target}
    {i₁ o₁ i₂ o₂ : C(ChordInterval,Target)}
    (u : ContinuationStrip D₁ lo₁ hi₁ i₁ o₁)
    (v : ContinuationStrip D₂ lo₂ hi₂ i₂ o₂)
    (hδ : 0 ≤ δ) (hu : ContinuationStripFullEndJets u δ)
    (hv : ContinuationStripFullEndJets v δ)
    (ho : ContMDiffOn 𝓘(ℝ) I ∞ (o₁ ∘ chordParameter) (Icc 0 1))
    (hi : ContMDiffOn 𝓘(ℝ) I ∞ (i₂ ∘ chordParameter) (Icc 0 1))
    (P : C(Square,Target))
    (hP : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap P) S₀)
    (a b l r : ℝ)
    (hl : ∀ z ∈ S₀, z.1 ≤ -l → stripMap P z = stripMap u.map (z+(a,0)))
    (hr : ∀ z ∈ S₀, r ≤ z.1 → stripMap P z = stripMap v.map (z+(b,0))) :
    Lon P := by
  let F := incl ∘ stripMap P
  let gL (t : ℝ) : Ambient := incl (o₁ (chordParameter t))
  let gR (t : ℝ) : Ambient := incl (i₂ (chordParameter t))
  have hF : ContDiffOn ℝ ∞ F S₀ := ((incl).contMDiff.comp_contMDiffOn hP).contDiffOn
  have hGL : DifferentiableOn ℝ gL (Icc (0 : ℝ) 1) :=
    ((incl).contMDiff.comp_contMDiffOn ho).contDiffOn.differentiableOn (by simp)
  have hGR : DifferentiableOn ℝ gR (Icc (0 : ℝ) 1) :=
    ((incl).contMDiff.comp_contMDiffOn hi).contDiffOn.differentiableOn (by simp)
  obtain ⟨rL,hrL,hL⟩ := ambientTailJets_of_continuationFullEndJets u hu incl (incl).contMDiff
  obtain ⟨rR,hrR,hR⟩ := ambientTailJets_of_continuationFullEndJets v hv incl (incl).contMDiff
  let η := min rL rR
  have hη : 0 < η := hδ.trans_lt (lt_min hrL hrR)
  have hjL : AmbientTailJets F (fun z ↦ gL z.2) true η := by
    have h₁ : AmbientTailJets (incl ∘ stripMap u.map) (fun z ↦ gL z.2) true rL := hL true
    have h₂ := (h₁.longitudinal a (by intro z; simp)).mono_rate (min_le_left rL rR)
    exact h₂.of_eventually_equal (a := l)
      (fun z hz hza ↦ congrArg incl (hl z hz (show z.1 < -l from hza).le))
  have hjR : AmbientTailJets F (fun z ↦ gR z.2) false η := by
    have h₁ : AmbientTailJets (incl ∘ stripMap v.map) (fun z ↦ gR z.2) false rR := hR false
    have h₂ := (h₁.longitudinal b (by intro z; simp)).mono_rate (min_le_right rL rR)
    exact h₂.of_eventually_equal (a := r)
      (fun z hz hza ↦ congrArg incl (hr z hz (show r < z.1 from hza).le))
  obtain ⟨CL,RL,_,_,hLeft⟩ := hjL 1
  obtain ⟨CR,RR,_,_,hRight⟩ := hjR 1
  have hc : ContinuousOn (stripLongitudinal F) S₀ :=
    (hF.continuousOn_fderivWithin uniqueDiffOn_closedStrip_sections (by simp)).clm_apply continuousOn_const
  have hd : DifferentiableOn ℝ F S₀ := hF.differentiableOn (by simp)
  have hBound (g : ℝ → Ambient) (hg : DifferentiableOn ℝ g (Icc (0 : ℝ) 1))
      {z : Point} (hz : z ∈ S₀) :
      ‖stripLongitudinal F z‖ ≤
        ‖iteratedFDerivWithin ℝ 1 (F - (fun w ↦ g w.2)) S₀ z‖ := by
    rw [← stripLongitudinal_sub_snd_eq F g hd hg hz]
    exact norm_stripLongitudinal_le_firstJet _ hz
  have hL2 : MemLp (stripLongitudinal F) 2 ν := by
    apply memLp_strip_of_exp_decay hc hη (C := max CL CR) (R := max RL RR) ?_ 2
    intro z hz houtside
    rcases le_abs.mp houtside with hpos | hneg
    · have hzR : RR ≤ z.1 := (le_max_right _ _).trans hpos
      simpa only [neg_mul] using (hBound gR hGR hz).trans ((hRight z hz hzR).trans
        (mul_le_mul_of_nonneg_right (le_max_right CL CR) (Real.exp_nonneg _)))
    · have hzL : z.1 ≤ -RL := by linarith [le_max_left RL RR]
      simpa only [neg_mul] using (hBound gL hGL hz).trans ((hLeft z hz hzL).trans
        (mul_le_mul_of_nonneg_right (le_max_left CL CR) (Real.exp_nonneg _)))
  apply MemLp.ae_eq ?_ hL2
  filter_upwards [full_measure_strip] with z hz
  exact DFunLike.congr_fun (fderivWithin_of_mem_nhds (show S₀ ∈ 𝓝 z from
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ h ↦ Ioo_subset_Icc_self h))) ds

section Recover

variable {B : EndBounds (D := D)} {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (E : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P)
local notation "State" => StripW1p δ E.planes 4
local notation "member" σ:max => (relativeMovingTube W forward E.tube T₀ (T₀+σ))

/-- At the same actual increment, weak regularity and the transported
longitudinal anchor construct the literal corrected native strip. -/
private theorem nativeAt_same_weak (hω : form.IsNondegenerate)
    (hδ : 0 < δ) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    {x : State} (hx : x ∈ E.tube.region)
    {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1)
    (g : ℝ × N₀ → Target)
    (hg : ContMDiff (𝓘(ℝ).prod I₀) I ∞ g)
    (hEmb : Manifold.IsSmoothEmbedding (𝓘(ℝ).prod I₀)
      (ModelWithCorners.prod 𝓘(ℝ,ℂ) I) ∞ (NativeSelectedContinuationZeroCharts.boundaryTrackGraph g))
    (hLag : ∀ s, hω.IsLagrangianEmbedding I₀ (fun p ↦ g (s,p)))
    (hRan : ∀ s, range (fun p ↦ g (s,p)) = (Lower (T₀+σ)) (stripParameter s))
    {input output : C(ChordInterval,Target)}
    (hEnds : ∀ t, P (chordStart,t) = output t ∧ P (chordFinish,t) = input t)
    (hPSides : ∀ q, P (q,chordStart) ∈ (Lower T₀) q ∧ P (q,chordFinish) ∈ Upper q)
    (hCentre : Lon P)
    (hWeak : ∀ᵐ z ∂ν, let ξ := (member σ).fullBoundedValue x z
      SpatialStripTube.coordinateWeakDerivative x z ds +
        (member σ).continuationPrincipalInFrame (Datum (T₀+σ)) z ξ
          (SpatialStripTube.coordinateWeakDerivative x z dt) +
        (member σ).continuationZerothResidualInFrame (Datum (T₀+σ)) z ξ = 0) :
    ∃ v : ContinuationStrip (Datum (T₀+σ)) (Lower (T₀+σ)) Upper input output,
      v.map = (member σ).map x := by
  let T := T₀+σ
  let S := member σ
  let D' := Datum T
  have hT : T ∈ Ioo (T₀-1) (T₀+1) := by
    obtain ⟨hl,hu⟩ := hσ
    change T₀+σ ∈ Ioo (T₀-1) (T₀+1)
    constructor <;> linarith
  have hxS : x ∈ S.region := by
    change x ∈ (member σ).region
    rw [relativeMovingTube_region]
    exact hx
  have hOnEnds := EndChart.full_ends W forward j₀ j₁ K₀ T₀ δ E.toEndChart T x
  have hSide := EndChart.full_sides W forward j₀ j₁ K₀ T₀ δ E.toEndChart T x hx
  have hSmooth := NativeSelectedContinuationZeroCharts.movingRelative_smooth S x hxS D'
    hω incl hδ.le hWeak g hg hEmb hLag j₁ hj₁ (by
      intro s
      rw [hRan s]
      exact hSide s)
  let read (p : Feature × Fibre) : Ambient := endPhysical W forward T₀ B (T,p)
  have hRead : ContDiff ℝ ∞ read :=
    (endPhysical_smooth W forward T₀ B).comp (contDiff_const.prodMk contDiff_id)
  have hrad : S.radius = B.radius :=
    (relativeMovingTube_radius W forward E.tube T₀ T).trans E.radius
  have hPhysical (z : Point) (hz : z ∈ S₀) (v : Fibre) (hv : v ∈ ball 0 S.radius) :
      read (stripMap E.features z,v) = incl (S.tube (z,v)) := by
    rw [hrad] at hv
    exact EndChart.physical W forward j₀ j₁ K₀ T₀ δ E.toEndChart hT hz hv
  have hξ := S.continuation_value_smooth_of_physicalSmooth incl E.features E.features_smooth
    read hRead hPhysical hxS hSmooth
  have hCore := S.mem_core_of_fullBoundedValue_contDiffOn hδ.le hxS hξ
  have hCentre' : Lon (E.tube.map 0) := by
    rw [E.centre]
    exact hCentre
  have hCentreσ : Lon (S.map 0) := by
    refine memLp_longitudinal_of_equal_tails
      ((incl).contMDiff.comp_contMDiffOn (E.tube.map_smooth_on_core E.tube.zero_mem_core)).contDiffOn
      ((incl).contMDiff.comp_contMDiffOn (S.map_smooth_on_core S.zero_mem_core)).contDiffOn
      (|T₀|+2) ?_ hCentre'
    intro z hz
    exact congrArg incl (relativeMovingTube_local_tails W forward E.tube T₀ hT
      (mem_sourceTails_of_le_abs hz) 0 (chordParameter z.2))
  have hL2 := S.continuation_memLp_physicalLongitudinal_anchored_two hδ x hxS hξ
    E.features E.features_smooth read hRead incl hPhysical B.jetBound B.jetBound_nonneg E.jets hCentreσ
  let ξ : Point → Fibre := S.fullBoundedValue x
  let ψ (z : Point) : Fibre := fderivWithin ℝ ξ S₀ z ds +
    S.continuationPrincipalInFrame D' z (ξ z) (fderivWithin ℝ ξ S₀ z dt) +
    S.continuationZerothResidualInFrame D' z (ξ z)
  have hξ' : ContDiffOn ℝ 1 ξ openStrip :=
    (hξ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hAE : ψ =ᵐ[ν] fun _ ↦ 0 := by
    filter_upwards [full_measure_strip,hWeak,S.coordinateWeakDerivative_ae_fderiv hδ.le x hξ']
      with z hz heq hd
    change SpatialStripTube.coordinateWeakDerivative x z = fderiv ℝ ξ z at hd
    rw [← fderivWithin_of_mem_nhds (show S₀ ∈ 𝓝 z from
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
        (fun _ h ↦ Ioo_subset_Icc_self h))] at hd
    change SpatialStripTube.coordinateWeakDerivative x z ds +
      S.continuationPrincipalInFrame D' z (ξ z) (SpatialStripTube.coordinateWeakDerivative x z dt) +
      S.continuationZerothResidualInFrame D' z (ξ z) = 0 at heq
    rw [hd] at heq
    exact heq
  obtain ⟨hJ,hZ⟩ := S.contDiffOn_continuationCoefficients incl D' hω
  have hd : ContinuousOn (fderivWithin ℝ ξ S₀) openStrip :=
    (hξ.continuousOn_fderivWithin uniqueDiffOn_closedStrip_sections (by simp)).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hξFeature : ContinuousOn (fun z ↦ (z,ξ z)) openStrip :=
    continuousOn_id.prodMk hξ'.continuousOn
  have hdom : MapsTo (fun z ↦ (z,ξ z)) openStrip S.continuationInteriorRegion :=
    fun z hz ↦ ⟨hz,S.value_ball hxS (closedStripValuePoint z)⟩
  have hψ : ContinuousOn ψ openStrip :=
    ((hd.clm_apply continuousOn_const).add
      ((hJ.continuousOn.comp hξFeature hdom).clm_apply (hd.clm_apply continuousOn_const))).add
      (hZ.continuousOn.comp hξFeature hdom)
  have hψZero := Measure.eqOn_open_of_ae_eq hAE
    (isOpen_Ioo.preimage continuous_snd) hψ continuousOn_const
  have hraw := S.fullBoundedValue_rawJet_of_contDiffOn hδ.le x hξ
  have hEq (z : Point) (hz : z ∈ openStrip) : continuationNativeResidual D' (S.map x) z = 0 := by
    apply (S.frame x z).injective
    calc
      S.frame x z (continuationNativeResidual D' (S.map x) z) = ψ z :=
        S.frame_continuationResidual_eq_coefficients D' hCore ξ hξ hraw hz
      _ = 0 := hψZero hz
      _ = S.frame x z 0 := (_root_.map_zero _).symm
  have hEnergy := ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp_of_structure_cap_at
    D' incl fullAmbientNormalize isOpen_ambientSphereOpen
    contMDiffOn_fullAmbientNormalize (by
      rintro _ ⟨y,rfl⟩
      exact inclusion_mem_ambientSphereOpen y)
    fullAmbientNormalize_inclusion (|T| + 2) (by positivity)
    (moving_structure_at_boundedLength Kplus Kminus bplus bminus T c)
    (S.map x) hSmooth hEq hL2
  have hWhole (q : ChordInterval) :
      S.map x (q,chordStart) ∈ (Lower T) q ∧ S.map x (q,chordFinish) ∈ Upper q := by
    obtain ⟨r,rfl⟩ := stripParameterHomeomorph.surjective q
    induction r using EReal.rec with
    | bot =>
      rw [stripParameterHomeomorph_bot,(hOnEnds chordStart).1,(hOnEnds chordFinish).1]
      simpa only [profile,compactClock_chordStart] using hPSides chordStart
    | coe s =>
      simpa only [stripParameterHomeomorph_coe] using hSide s
    | top =>
      rw [stripParameterHomeomorph_top,(hOnEnds chordStart).2,(hOnEnds chordFinish).2]
      simpa only [profile,compactClock_chordFinish] using hPSides chordFinish
  exact ⟨⟨S.map x,fun t ↦ (hOnEnds t).1.trans (hEnds t).1,
    fun t ↦ (hOnEnds t).2.trans (hEnds t).2,
    fun q ↦ (hWhole q).1,fun q ↦ (hWhole q).2,hSmooth,hEq,hEnergy⟩,rfl⟩

end Recover


section Negative

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))} {i x y : HamiltonianChord A L₀ L₁}
  (C : ChordFlowCoordinates A L₀ L₁ x.val Z)
  (w : ContinuationStrip (translatedData Kplus Kminus bplus bminus T₀ c)
    (fun q ↦ cobordismFixedBoundaryLower (profile W forward T₀ q) K₀)
    (fun _ : ChordInterval ↦ range j₁) i.val x.val) (u : Strip A x y)
  {X : EndFamilyAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c u.map w.map (negativeBreakingPreglue C w u) (fun t ↦ -t)}
  {V : (ℝ × ℝ) → ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2))) ≃L[ℝ]
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))}
  {J₀ : InteriorPhaseTest ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2)))}
  {M : ℝ}
  (Q : EndTail W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X V J₀ false M)

/-- The original negative breaking correction yields the literal native
strip at its solved positive neck with unchanged selected parameter and full paths. -/
theorem EndTail.eventually_native_negative
    (hω : form.IsNondegenerate) (hδ : 0 < δ)
    (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (track : ℝ → ℝ × N₀ → Target)
    (hTrack : ∀ T,
      ContMDiff (𝓘(ℝ).prod I₀) I ∞ (track T) ∧
      Manifold.IsSmoothEmbedding (𝓘(ℝ).prod I₀) (ModelWithCorners.prod 𝓘(ℝ,ℂ) I) ∞
        (NativeSelectedContinuationZeroCharts.boundaryTrackGraph (track T)) ∧
      (∀ s, hω.IsLagrangianEmbedding I₀ (fun p ↦ track T (s,p))) ∧
      ∀ s, range (fun p ↦ track T (s,p)) = (Lower T) (stripParameter s))
    (hw : ContinuationStripFullEndJets w δ) (hu : ContinuationStripFullEndJets u.toContinuation δ)
    {N : ℝ} (hN : NegativeBreakingPreglueAt C w u N) :
    ∀ᶠ R in atTop, ∀ h : Q.start ≤ R,
      ∃ v : ContinuationStrip
        (Datum (EndTail.length W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q R h))
        (Lower (EndTail.length W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q R h)) Upper
        i.val y.val, v.map = EndTail.read W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q R h := by
  have hW := EndTail.eventually_weakEquation_at_actual_increment W forward j₀ j₁ K₀ T₀ δ
    Kplus Kminus bplus bminus c Q hω hδ.le
  filter_upwards [hW,eventually_ge_atTop N] with R hWeak hR h
  let E := X.equation R (Q.start_le.trans h)
  let b := (Q.state R h).1
  let σ := (Q.state R h).2
  let T := EndTail.length W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q R h
  obtain ⟨hx,hσ,_,_,_,_⟩ := Q.corrected R h
  obtain ⟨hg,hEmb,hLag,hRan⟩ := hTrack T
  have hAt := hN.at_length R hR
  have hCentre : Lon (negativeBreakingPreglue C w u R) := by
    apply signed_preglue_longitudinal_two (δ := δ) u.toContinuation w hδ.le hu hw
      y.property.2.2.1 i.property.2.2.1 _ hAt.smooth R (0 : ℝ) (R/2+1) (-(R/2)+1)
    · intro z hz hs
      exact hAt.beyond z hz (by linarith)
    · intro z hz hs
      rw [show (z+((0 : ℝ),0)) = z from add_zero z]
      exact hAt.central z hz hs
  exact nativeAt_same_weak W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E
    hω hδ hj₁ (x := b) hx (σ := σ) hσ (track T) hg hEmb hLag hRan
    (fun t ↦ ⟨hAt.atOutput t,hAt.atInput t⟩)
    (fun q ↦ ⟨hAt.atLower q,hAt.atUpper q⟩) hCentre (hWeak h)

end Negative


section Positive

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))} {o x y : HamiltonianChord A L₀ L₁}
  (C : ChordFlowCoordinates A L₀ L₁ x.val Z)
  (w : ContinuationStrip (translatedData Kplus Kminus bplus bminus T₀ c)
    (fun q ↦ cobordismFixedBoundaryLower (profile W forward T₀ q) K₀)
    (fun _ : ChordInterval ↦ range j₁) x.val o.val) (u : Strip A y x)
  {X : EndFamilyAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c w.map u.map (positiveBreakingPreglue C w u) (fun t ↦ t)}
  {V : (ℝ × ℝ) → ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2))) ≃L[ℝ]
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))}
  {J₀ : InteriorPhaseTest ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2)))}
  {M : ℝ}
  (Q : EndTail W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X V J₀ true M)

/-- The original positive breaking correction yields the literal native
strip at its solved positive neck with unchanged selected parameter and full paths. -/
theorem EndTail.eventually_native_positive
    (hω : form.IsNondegenerate) (hδ : 0 < δ)
    (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (track : ℝ → ℝ × N₀ → Target)
    (hTrack : ∀ T,
      ContMDiff (𝓘(ℝ).prod I₀) I ∞ (track T) ∧
      Manifold.IsSmoothEmbedding (𝓘(ℝ).prod I₀) (ModelWithCorners.prod 𝓘(ℝ,ℂ) I) ∞
        (NativeSelectedContinuationZeroCharts.boundaryTrackGraph (track T)) ∧
      (∀ s, hω.IsLagrangianEmbedding I₀ (fun p ↦ track T (s,p))) ∧
      ∀ s, range (fun p ↦ track T (s,p)) = (Lower T) (stripParameter s))
    (hw : ContinuationStripFullEndJets w δ) (hu : ContinuationStripFullEndJets u.toContinuation δ)
    {N : ℝ} (hN : PositiveBreakingPreglueAt C w u N) :
    ∀ᶠ R in atTop, ∀ h : Q.start ≤ R,
      ∃ v : ContinuationStrip
        (Datum (EndTail.length W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q R h))
        (Lower (EndTail.length W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q R h)) Upper
        y.val o.val, v.map = EndTail.read W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q R h := by
  have hW := EndTail.eventually_weakEquation_at_actual_increment W forward j₀ j₁ K₀ T₀ δ
    Kplus Kminus bplus bminus c Q hω hδ.le
  filter_upwards [hW,eventually_ge_atTop N] with R hWeak hR h
  let E := X.equation R (Q.start_le.trans h)
  let b := (Q.state R h).1
  let σ := (Q.state R h).2
  let T := EndTail.length W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c Q R h
  obtain ⟨hx,hσ,_,_,_,_⟩ := Q.corrected R h
  obtain ⟨hg,hEmb,hLag,hRan⟩ := hTrack T
  have hAt := hN.at_length R hR
  have hCentre : Lon (positiveBreakingPreglue C w u R) := by
    apply signed_preglue_longitudinal_two (δ := δ) w u.toContinuation hδ.le hw hu
      o.property.2.2.1 y.property.2.2.1 _ hAt.smooth (0 : ℝ) (-R) (1-R/2) (R/2+1)
    · intro z hz hs
      rw [show (z+((0 : ℝ),0)) = z from add_zero z]
      exact hAt.central z hz (by linarith)
    · intro z hz hs
      have hb := hAt.beyond z hz hs
      simp only [sub_eq_add_neg,Prod.neg_mk,neg_zero] at hb
      exact hb
  exact nativeAt_same_weak W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E
    hω hδ hj₁ (x := b) hx (σ := σ) hσ (track T) hg hEmb hLag hRan
    (fun t ↦ ⟨hAt.atOutput t,hAt.atInput t⟩)
    (fun q ↦ ⟨hAt.atLower q,hAt.atUpper q⟩) hCentre (hWeak h)

end Positive


/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_native_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_native_negative

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_native_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_native_positive

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
