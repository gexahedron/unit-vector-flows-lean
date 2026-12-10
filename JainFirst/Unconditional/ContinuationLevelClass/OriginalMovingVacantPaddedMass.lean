module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactBoundaryPaddedChoice
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscOrderedZero
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedBoundaryGap

/-! Whole padded native mass on an actual moving vacant band.

The analytic input is the existing selected graph equation and compact
confinement. The geometric exclusion is the original zero-ring conclusion
already proved for every strict intermediate scale of an actual maximal
packing. Neither a total residual mass limit nor small image diameter is
assumed. This is a local vacant-band result, not forest class conservation.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable StableExtraction
  Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))
local notation "HP" => boundaryHalfPlane

private theorem cylindrical_selected_boundary_padded_mass_or_probe
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ x : R2 × Target, (g x).1 = x.1)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set Target} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u σ shift n z)).2 ∈ range j)
    {x : Target} (hx : x ∈ K) (hxTr : (g.symm (q,x)).2 ∈ range j)
    {θ : ℝ} (hθ : 0 < θ) :
    let e := cylindricalNeckEuclideanReadback (edge := edge)
    let w := selectedBubbleWindowMap u σ shift
    let B := boundarySourceAffine top q
    ∃ η > 0, ∃ δ > 0,
      ∀ {c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      Tendsto c atTop (𝓝 0) → (∀ n, 0 < ε n) → (∀ n, 0 < ρ n) →
      Tendsto ρ atTop (𝓝 0) → Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0) →
      (∀ n, (c n).im = 0) →
      ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ᶠ n in atTop, let z := B (c n + (ρ n*(2*b) : ℝ));
        dist (e (g.symm (z,w n z))) (e (g.symm (q,x))) < η) →
      (∀ᶠ n in atTop,
        let T := boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
        volume.real T +
          (∫ z in T, selectedShiftedBubbleDensity u σ shift n (LInv (B z))) < θ) ∨
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ z : ℕ → ℂ,
        ∀ n, z n ∈ boundaryNeckHalfAnnulus (c (τ n)) (ε (τ n)*a/2) (2*(ρ (τ n)*b)) ∧
          MapsTo B (boundaryNeckProbe (c (τ n)) (z n)) Floer.closedStrip ∧
          δ ≤ ∫ v in boundaryNeckProbe (c (τ n)) (z n),
            selectedShiftedBubbleDensity u (σ ∘ τ) (shift ∘ τ) n (LInv (B v)) := by
  classical
  let A := closedBall q 1
  let V := ball q 1
  let B := boundarySourceAffine top q
  let O := ball (0 : ℂ) 1 ∩ B ⁻¹' V
  let w := selectedBubbleWindowMap u σ shift
  let e := cylindricalNeckEuclideanReadback (edge := edge)
  have hV : IsOpen V := isOpen_ball
  have hVA : V ⊆ A := ball_subset_closedBall
  have hBcont : Continuous B := (boundarySourceAffine_smooth top q).continuous
  have hOne : (0 : ℂ) ∈ O := ⟨mem_ball_self one_pos,by
    change B 0 ∈ V
    rw [show B 0 = q from boundarySourceAffine_zero top q]
    exact mem_ball_self one_pos⟩
  have hO : IsOpen O := isOpen_ball.inter (hV.preimage hBcont)
  obtain ⟨C,hC,U,hKU,htame⟩ := hData.tame_neighborhood
  let Ωg := (graphPlaneForm C hC.ne').prod Ω
  have hΩg : Ωg.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hΩ
  let jG := Prod.map (graphBoundaryLine q.2) j
  have hLG : hΩg.isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod I') jG :=
    graphProductLabel_isLagrangian C hC.ne' q.2 hω hLag
  have hCG : IsClosed (range jG) := graphProductLabel_closed q.2 hClosed
  have hTr (z : R2) (hz : z.2 = q.2) (v : Target) (hv : (g.symm (z,v)).2 ∈ range j) :
      g.symm (z,v) ∈ range jG := by
    rw [show range jG = {a : R2 | a.2 = q.2} ×ˢ range j from graphProductLabel_range q.2 j]
    have hf := (hFirst (g.symm (z,v))).symm.trans (congrArg Prod.fst (g.apply_symm_apply (z,v)))
    exact ⟨(congrArg Prod.snd hf).trans hz,hv⟩
  obtain ⟨η,hη,hAltNative⟩ := exists_native_boundary_neck_small_area_or_charged_ball
    hω D' g hΩg U htame hLG hCG (cylindrical_neck_euclidean_smoothEmbedding (edge := edge))
    (isCompact_closedBall q 1) hK hKU top hq (mem_closedBall_self zero_le_one)
    hx (hTr q rfl x hxTr)
  obtain ⟨δ,hδ,hAltNative'⟩ := hAltNative hθ
  refine ⟨η,hη,δ/2,half_pos hδ,?_⟩
  intro c ε ρ hc hε hρ hρ₀ hRatio hReal a b ha hb hAnchor
  let aa (n : ℕ) := ε n*a/2
  let bb (n : ℕ) := 2*(ρ n*b)
  let Ainv := Complex.measurableEquivRealProd.symm
  let fMap : ℂ → ℂ := Ainv ∘ B
  let f (n : ℕ) := selectedShiftedBubbleDensity u σ shift n ∘ fMap
  let P (n : ℕ) := volume.real (boundaryNeckHalfAnnulus (c n) (aa n) (bb n)) +
    (∫ z in boundaryNeckHalfAnnulus (c n) (aa n) (bb n), f n z) < θ
  have hMP : MeasurePreserving fMap :=
    Complex.volume_preserving_equiv_real_prod.symm.comp (measurePreserving_boundarySourceAffine top q)
  have hMe : MeasurableEmbedding fMap :=
    Ainv.measurableEmbedding.comp (measurableEmbedding_boundarySourceAffine top q)
  have hbb₀ : Tendsto bb atTop (𝓝 0) :=
    by simpa only [zero_mul,mul_zero] using (hρ₀.mul_const b).const_mul 2
  have hGeom : ∀ᶠ n in atTop, aa n ≤ bb n := by
    have h0 : Tendsto (fun n ↦ (ε n/ρ n)*(a/2)) atTop (𝓝 0) :=
      by simpa only [zero_mul] using hRatio.mul_const (a/2)
    filter_upwards [h0.eventually (gt_mem_nhds (by positivity : 0 < 2*b))] with n hn
    rw [show (ε n/ρ n)*(a/2) = (ε n*a/2)/ρ n by ring] at hn
    change ε n*a/2 ≤ 2*(ρ n*b)
    linarith [(div_lt_iff₀ (hρ n)).1 hn]
  have hWide : ∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (aa n/2) (2*bb n) ⊆ O := by
    filter_upwards [shrinking_interior_neck_annulus_eventually_subset
      (a := fun n ↦ aa n/2) (b := 1) (hO.mem_nhds hOne) hc hbb₀] with n hn z hz
    rw [mul_one] at hn
    exact hn hz.2
  have hAt {z : R2} (hz : z ∈ openStrip) (hza : z ∈ A) : LInv z ∈ SO ∩ L ⁻¹' A := by
    have he := Complex.equivRealProdCLM.apply_symm_apply z
    refine ⟨?_,?_⟩
    · change (L (LInv z)).2 ∈ Ioo (0 : ℝ) 1
      rwa [he]
    · change L (LInv z) ∈ A
      rwa [he]
  have hAlt : ∀ᶠ n in atTop, P n ∨
      ∃ z ∈ boundaryNeckHalfAnnulus (c n) (aa n) (bb n),
        δ ≤ volume.real (boundaryNeckProbe (c n) z) +
          ∫ v in boundaryNeckProbe (c n) z, f n v := by
    filter_upwards [hWide,hData.native,hTrace,hAnchor,hGeom] with n hT hn ht hAn hG
    let T := boundaryNeckHalfAnnulus (c n) (aa n/2) (2*bb n)
    have hTMeas : MeasurableSet T := (boundaryNeckHalfAnnulus_isCompact _ _ _).measurableSet
    have hEq (z : R2) (hz : z ∈ openStrip ∩ V) : LocalContinuationEquation D' (w n) z := by
      simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hn _ (hAt hz.1 (hVA hz.2))).1
    have hTr' (z : R2) (hz : z ∈ V) (hzq : z.2 = q.2) :
        g.symm (z,w n z) ∈ range jG :=
      hTr z hzq (w n z) (ht z (hVA hz) hzq)
    have hEqAE : f n =ᵐ[volume.restrict T] (localContinuationDensity D' (w n) ∘ B) := by
      have hAe : ∀ᵐ z : ℂ, z.im ≠ 0 := by
        rw [ae_iff]
        simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
      have hNe : ∀ᵐ z ∂volume.restrict T, z.im ≠ 0 :=
        ae_restrict_of_ae hAe
      filter_upwards [ae_restrict_mem hTMeas,hNe] with z hz hne
      have hIm : 0 < z.im := lt_of_le_of_ne hz.1 (Ne.symm hne)
      have hz' : B z ∈ openStrip :=
        boundarySourceAffine_mem_openStrip top hq le_rfl (hT hz).1 hIm
      change selectedShiftedBubbleDensity u σ shift n (LInv (B z)) =
        localContinuationDensity D' (w n) (B z)
      simpa only [Complex.equivRealProdCLM.apply_symm_apply] using
        (hn _ (hAt hz' (hVA (hT hz).2))).2
    have hInt := (((hMP.integrable_comp_emb hMe).2
      (selected_shifted_bubble_density_control u σ shift n).1).integrableOn (s := T)).congr hEqAE
    have hAn' : dist (e (g.symm (B (c n + (bb n : ℂ)),w n (B (c n + (bb n : ℂ))))))
        (e (g.symm (q,x))) < η := by
      simpa only [bb,show 2*(ρ n*b) = ρ n*(2*b) by ring] using hAn
    have hApos : 0 < aa n := half_pos (mul_pos (hε n) ha)
    have hAECmp (A' : Set ℂ) (hA' : A' ⊆ T) : f n =ᵐ[volume.restrict A']
        (localContinuationDensity D' (w n) ∘ B) :=
      ae_mono (Measure.restrict_mono hA' le_rfl) hEqAE
    rcases hAltNative' hV hVA
        (((u (σ n)).compactStripShift_smooth (shift n)).mono inter_subset_left)
        ((hConf n).mono_left inter_subset_left) hEq hTr' (hReal n) hApos hG
        (fun z hz ↦ (hT hz).1) (fun z hz ↦ (hT hz).2) hInt hAn' with hSmall | ⟨z,hz,hMass⟩
    · left
      let S := boundaryNeckHalfAnnulus (c n) (aa n) (bb n)
      change volume.real S + (∫ z in S, f n z) < θ
      have hST : S ⊆ T := by
        intro z hz
        exact ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
      rw [integral_congr_ae (hAECmp S hST)]
      exact hSmall
    · right
      refine ⟨z,hz,?_⟩
      rw [integral_congr_ae (hAECmp _ (boundaryNeckProbe_subset_wide hz))]
      exact hMass
  by_cases hSmall : ∀ᶠ n in atTop, P n
  · exact Or.inl hSmall
  · obtain ⟨τ,hτ,z,hz⟩ := exists_native_boundary_neck_charge_subsequence hbb₀ hδ hWide hAlt hSmall
    right
    refine ⟨τ,hτ,z,?_⟩
    intro n
    have hCont : MapsTo B (boundaryNeckProbe (c (τ n)) (z n)) Floer.closedStrip := by
      intro v hv
      exact boundarySourceAffine_mem_strip top hq le_rfl
        ⟨hv.1,((hz n).1 (boundaryNeckProbe_subset_wide (hz n).2.1 hv)).1⟩
    exact ⟨(hz n).2.1,hCont,(hz n).2.2⟩

private theorem cylindrical_selected_signed_padded_mass_or_strict_original_charge
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ x : R2 × Target, (g x).1 = x.1)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (upper : Bool) {p : R2} (hp : p.2 = if upper then 1 else 0)
    {K : Set Target} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall p 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall p 1, z.2 = p.2 →
      (g.symm (z,selectedBubbleWindowMap u σ shift n z)).2 ∈ range j)
    {x : Target} (hx : x ∈ K) (hxTr : (g.symm (p,x)).2 ∈ range j)
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0))
    (hReal : ∀ n, (c n).im = 0)
    {parent : ℝ → Target} (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x))
    {rParent : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0 : ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine upper p (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    {θ : ℝ} (hθ : 0 < θ) :
    (∃ A > 0, ∃ B > 0, ∀ a ≥ A, ∀ b ∈ Ioo 0 B, ∀ᶠ n in atTop,
      let T := boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
      let Q := originalNeckProbeFootprint (boundarySourceAffine upper p) (shift n) T
      Q ⊆ Floer.closedStrip ∧ volume.real T + (∫ q in Q, continuationDensity D (u (σ n)).map q) < θ) ∨
    ∃ δ > 0, ∃ (τ : ℕ → ℕ) (z : ℕ → ℂ) (d : ℕ → ℝ),
      StrictMono τ ∧ Tendsto z atTop (𝓝 0) ∧ (∀ n, d n = ‖z n-c (τ n)‖ ∧ 0 < d n ∧ z n ∈ HP) ∧
      Tendsto d atTop (𝓝 0) ∧ Tendsto (fun n ↦ ε (τ n)/d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n/ρ (τ n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let Q := originalNeckProbeFootprint (boundarySourceAffine upper p) (shift (τ n))
          (boundaryNeckProbe (c (τ n)) (z n))
        Q ⊆ Floer.closedStrip ∧ δ ≤ ∫ q in Q, continuationDensity D (u ((σ ∘ τ) n)).map q := by
  classical
  let B := boundarySourceAffine upper p
  let e := fun y : R2 × Target ↦ cylindricalNeckEuclideanReadback (edge := edge) (g.symm y)
  let w := selectedBubbleWindowMap u σ shift
  obtain ⟨η,hη,δ,hδ,hAlt⟩ := cylindrical_selected_boundary_padded_mass_or_probe
    u σ shift D' g hFirst hLag hClosed upper hp hK hConf hData hTrace hx hxTr hθ
  have hE : Continuous e := (cylindrical_neck_euclidean_smoothEmbedding (edge := edge)).contMDiff.continuous.comp
    g.symm.contMDiff.continuous
  have hPx : Continuous (fun v : Target ↦ e (p,v)) := hE.comp (continuous_const.prodMk continuous_id)
  have hParF := ((hPx.tendsto x).comp hParent).eventually (ball_mem_nhds (e (p,x)) hη)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhdsWithin_iff.1 hParF
  let b₀ := min r rParent / 2
  have hb₀ : 0 < b₀ := half_pos (lt_min hr hrParent)
  have hb₀r : b₀ < r := by dsimp [b₀]; linarith [min_le_left r rParent]
  have hb₀1 : b₀ < rParent := by dsimp [b₀]; linarith [min_le_right r rParent]
  have hAnch (t : ℝ) (ht : 0 < t) (htb : t ≤ b₀) :
      ∀ᶠ n in atTop, dist (e (B (c n + ((ρ n*t : ℝ) : ℂ)),w n (B (c n + ((ρ n*t : ℝ) : ℂ)))))
        (e (p,x)) < η := by
    have hPos : t ∈ Ioo (0 : ℝ) rParent := ⟨ht,htb.trans_lt hb₀1⟩
    have hNear : t ∈ ball (0 : ℝ) r := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
      exact htb.trans_lt hb₀r
    have hu := hrV ⟨hNear,ht⟩
    have hRad : Tendsto (fun n ↦ ((ρ n*t : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have h := hρ₀.mul_const t
      rw [zero_mul] at h
      simpa only [Function.comp_def,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h
    have hSum : Tendsto (fun n ↦ c n + ((ρ n*t : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [add_zero] using hc.add hRad
    have hPosLim : Tendsto (fun n ↦ B (c n + ((ρ n*t : ℝ) : ℂ))) atTop (𝓝 p) := by
      simpa only [Function.comp_def,add_zero,B,boundarySourceAffine_zero] using
        ((boundarySourceAffine_smooth upper p).continuous.tendsto (0 : ℂ)).comp hSum
    have hG := (hE.tendsto (p,parent t)).comp (hPosLim.prodMk_nhds (hOut t hPos))
    have hball : e (p,parent t) ∈ ball (e (p,x)) η := hu
    exact hG.eventually (isOpen_ball.mem_nhds hball)
  let f (n : ℕ) (q : ℂ) := selectedShiftedBubbleDensity u σ shift n (LInv (B q))

  let Small (a b : ℝ) (n : ℕ) :=
    let T := boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
    volume.real T + (∫ z in T, f n z) < θ
  by_cases hPadded : ∃ a₀ > 0, ∃ b₁ > 0, ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₁, ∀ᶠ n in atTop, Small a b n
  · obtain ⟨a₀,ha₀,b₁,hb₁,hT⟩ := hPadded
    refine Or.inl ⟨a₀,ha₀,b₁,hb₁,fun a ha b hb ↦ ?_⟩
    have hR : Tendsto (fun n ↦ ‖c n‖+2*(ρ n*b)) atTop (𝓝 0) := by
      simpa only [norm_zero,zero_mul,mul_zero,zero_add] using
        hc.norm.add ((hρ₀.mul_const b).const_mul 2)
    filter_upwards [hT a ha b hb,hR.eventually (Iio_mem_nhds zero_lt_one)] with n hN hSize
    let T := boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
    change ‖c n‖+2*(ρ n*b) < 1 at hSize
    have hStrip : MapsTo B T Floer.closedStrip := by
      intro z hz
      apply boundarySourceAffine_mem_strip upper hp le_rfl
      refine ⟨hz.1,mem_ball_zero_iff.2 ?_⟩
      have hh : ‖z‖ ≤ ‖z-c n‖+‖c n‖ := by
        calc
          ‖z‖ = ‖(z-c n)+c n‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have hP := hz.2.2
      linarith only [hh,hP,hSize]
    have hI := integral_original_neck_probe u σ shift n (A := B)
      (measurePreserving_boundarySourceAffine upper p) (measurableEmbedding_boundarySourceAffine upper p) hStrip
    have hNorm : volume.real T + (∫ z in T,f n z) < θ := hN
    rw [show (∫ z in T,f n z) = ∫ q in originalNeckProbeFootprint B (shift n) T,
        continuationDensity D (u (σ n)).map q from hI] at hNorm
    exact ⟨originalNeckProbeFootprint_subset (shift n) hStrip,hNorm⟩
  have hF (k : ℕ) : ∃ᶠ n in atTop, ∃ z ∈ boundaryNeckHalfAnnulus (c n) (((k:ℝ)+1)*ε n)
      (b₀*ρ n/((k:ℝ)+1)), δ ≤ ∫ q in boundaryNeckProbe (c n) z, f n q := by
    let M : ℝ := (k:ℝ)+1
    let A : ℝ := 2*M
    let V : ℝ := b₀/(2*M)
    have hM : 0 < M := by dsimp only [M]; positivity
    have hM₁ : 1 ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hA : 0 < A := mul_pos two_pos hM
    have hV : 0 < V := div_pos hb₀ hA
    have hBad : ∃ a ≥ A, ∃ b ∈ Ioo 0 V, ¬ ∀ᶠ n in atTop, Small a b n := by
      by_contra h
      apply hPadded
      refine ⟨A,hA,V,hV,fun a ha b hb ↦ ?_⟩
      by_contra h'
      exact h ⟨a,ha,b,hb,h'⟩
    obtain ⟨a,ha,b,hb,hBadN⟩ := hBad
    have hbW : 2*b ≤ b₀ := by
      have heq : 2*V = b₀/M := by dsimp only [V]; field_simp [hM.ne']
      have hBV := mul_le_mul_of_nonneg_left hb.2.le (show 0 ≤ (2:ℝ) by norm_num)
      rw [heq] at hBV
      exact hBV.trans (div_le_self hb₀.le hM₁)
    rcases hAlt hc hε hρ hρ₀ hRatio hReal (hA.trans_le ha) hb.1
      (hAnch (2*b) (mul_pos two_pos hb.1) hbW) with hDone | ⟨κ,hκ,z,hz⟩
    · exact (hBadN hDone).elim
    apply hκ.tendsto_atTop.frequently
    refine (Eventually.of_forall fun n ↦ ?_).frequently
    refine ⟨z n,?_,?_⟩
    · have hLo : M*ε (κ n) ≤ ε (κ n)*a/2 := by
        calc
          M*ε (κ n) = ε (κ n)*A/2 := by dsimp only [A]; ring
          _ ≤ _ := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha (hε (κ n)).le) (by norm_num)
      have hHi : 2*(ρ (κ n)*b) ≤ b₀*ρ (κ n)/M := by
        calc
          2*(ρ (κ n)*b) ≤ 2*(ρ (κ n)*V) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb.2.le (hρ (κ n)).le) (by norm_num)
          _ = _ := by dsimp only [V]; field_simp [hM.ne']
      exact ⟨(hz n).1.1,hLo.trans (hz n).1.2.1,(hz n).1.2.2.trans hHi⟩
    · simpa only [f,B,selectedShiftedBubbleDensity,Function.comp_apply] using (hz n).2.2
  obtain ⟨τ,z,hτ,hz,hd,hd₀,hSmall,hLarge,hPay⟩ :=
    exists_strict_diagonal_intermediate_boundary_neck_probe hε hρ hρ₀ hc hb₀
      (f := f) (R := fun _ _ ↦ True) (fun _ ↦ Eventually.of_forall fun _ ↦ trivial) hF
  let d (n : ℕ) := ‖z n-c (τ n)‖
  refine Or.inr ⟨δ,hδ,τ,z,d,hτ,hz,fun n ↦ ⟨rfl,hd n,(hPay n).2.1⟩,hd₀,hSmall,hLarge,?_⟩
  have hWide : ∀ᶠ n in atTop, ‖z n‖ + d n/2 < 1 := by
    have h := hz.norm.add (hd₀.div_const 2)
    rw [norm_zero,zero_div,zero_add] at h
    exact h.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hWide] with n hn
  let S := boundaryNeckProbe (c (τ n)) (z n)
  have hStrip : MapsTo B S Floer.closedStrip := by
    intro q hq
    have hQ : ‖q‖ < 1 := by
      have hb : ‖q-z n‖ ≤ d n/2 := by simpa only [mem_closedBall,dist_eq_norm,d] using hq.2
      have htri : ‖q‖ ≤ ‖q-z n‖ + ‖z n‖ := by
        calc
          ‖q‖ = ‖(q-z n)+z n‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith
    exact boundarySourceAffine_mem_strip upper hp le_rfl ⟨hq.1,by simpa only [mem_ball,dist_zero_right] using hQ⟩
  have hMass := (hPay n).2.2
  have hI := integral_original_neck_probe u σ shift (τ n) (A := B) (measurePreserving_boundarySourceAffine upper p)
    (measurableEmbedding_boundarySourceAffine upper p) hStrip
  exact ⟨originalNeckProbeFootprint_subset (shift (τ n)) hStrip,hI ▸ hMass⟩

/-- Every actual vacant signed band has arbitrarily small whole padded
native mass at deep fixed cuts. The zero-ring premise is exactly the
same-source conclusion supplied by actual maximality for every strict
intermediate scale. The eventual threshold may depend on both cuts. -/
theorem cylindrical_selected_vacant_padded_half_annuli_small_mass
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ x : R2 × Target, (g x).1 = x.1)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set Target} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u σ shift n z)).2 ∈ range j)
    {x : Target} (hx : x ∈ K) (hxTr : (g.symm (q,x)).2 ∈ range j)
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0)) (hReal : ∀ n, (c n).im = 0)
    {parent : ℝ → Target} (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x))
    {rParent : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0 : ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top q (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    (hClean : ∀ (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ ε (τ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/ρ (τ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let W (n : ℕ) := originalNeckProbeFootprint (boundarySourceAffine top q) (shift (τ (κ n)))
          (planeRescale (c (τ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop, W n ⊆ Floer.closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in W n, continuationDensity D (u (σ (τ (κ n)))).map z) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ A₀ > 0, ∃ b₀ > 0, ∀ A ≥ A₀, ∀ b ∈ Ioo 0 b₀, ∀ᶠ n in atTop,
      let T := boundaryNeckHalfAnnulus (c n) (ε n*A/2) (2*(ρ n*b))
      let W := originalNeckProbeFootprint (boundarySourceAffine top q) (shift n) T
      W ⊆ Floer.closedStrip ∧ volume.real T +
        (∫ z in W, continuationDensity D (u (σ n)).map z) < θ := by
  rcases cylindrical_selected_signed_padded_mass_or_strict_original_charge
    u σ shift D' g hFirst hLag hClosed top hq hK hConf hData hTrace hx hxTr
    hc hε hρ hρ₀ hRatio hReal hParent hrParent hOut hθ with h | h
  · exact h
  · exfalso
    obtain ⟨δ,hδ,τ,z,d,hτ,_,hD,hD₀,hSmall,hLarge,hPay⟩ := h
    obtain ⟨κ,hκ,hStrip,hZero⟩ := hClean τ d hτ (fun n ↦ (hD n).2.1) hD₀ hSmall hLarge
    let B := boundarySourceAffine top q
    let W (n : ℕ) := originalNeckProbeFootprint B (shift (τ (κ n)))
      (planeRescale (c (τ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
    have hWm (n : ℕ) : MeasurableSet (W n) := by
      have hR : Continuous (planeRescale (c (τ (κ n))) (d (κ n))) := by
        unfold planeRescale
        fun_prop
      have hB : Continuous (fun z ↦ B z + (shift (τ (κ n)), (0 : ℝ))) :=
        (boundarySourceAffine_smooth top q).continuous.add continuous_const
      exact ((nativeBoundaryProbeRing_compact.image hR).image hB).measurableSet
    have hMass : ∀ᶠ n in atTop, δ ≤ ∫ z in W n, continuationDensity D (u ((σ ∘ τ ∘ κ) n)).map z := by
      filter_upwards [hStrip,hκ.tendsto_atTop.eventually hPay] with n hn hPayN
      have hSub : originalNeckProbeFootprint B (shift (τ (κ n)))
          (boundaryNeckProbe (c (τ (κ n))) (z (κ n))) ⊆ W n := by
        apply image_mono
        rw [(hD (κ n)).1]
        exact native_boundary_probe_subset_fixed_rescaled_ring (hReal (τ (κ n)))
          ((hD (κ n)).1 ▸ (hD (κ n)).2.1)
      have hNonneg : ∀ᵐ z ∂volume.restrict (W n), 0 ≤ continuationDensity D (u ((σ ∘ τ ∘ κ) n)).map z := by
        filter_upwards [ae_restrict_mem (hWm n),
          ae_restrict_of_ae (Extraction.SmallEnergy.closedStrip_ae_le_openStrip hn)] with z hz hO
        exact (u ((σ ∘ τ ∘ κ) n)).density_nonneg (hO hz)
      exact hPayN.2.trans (setIntegral_mono_set
        ((continuationDensity_integrable_closed (u ((σ ∘ τ ∘ κ) n))).mono_set hn) hNonneg
        hSub.eventuallySubset)
    obtain ⟨n,hn,hn'⟩ := (hMass.and (hZero.eventually (Iio_mem_nhds (show (0 : ℝ) < δ from hδ)))).exists
    exact (not_lt_of_ge hn) hn'

/-- Keep the very same ordered mark readout and its original selected
maps, and derive padded-mass control in every vacant band. Each outer
anchor and its literal frozen label comes from that readout. The strict
intermediate zero-ring tests are inherited on the readout's selection. -/
theorem cylindrical_selected_boundary_ordered_readout_with_vacant_padded_mass
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (hσ : StrictMono σ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ x : R2 × Target, (g x).1 = x.1)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set Target} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u σ shift n z)).2 ∈ range j)
    {x y : Target} (hx : x ∈ K) (hy : y ∈ K) (hxTr : (g.symm (q,x)).2 ∈ range j)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {m : ℕ} (hmPos : 0 < m)
    (width : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n, 0 < width i n) (hw₀ : ∀ i, Tendsto (width i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (width i) (width j))
    (Z : SignedBoundaryNeckMiddleIndex m → Finset ℂ) :
    let B := boundarySourceAffine top q
    let w := selectedBubbleWindowMap u σ shift
    (∀ i T, IsCompact T → T ⊆ HP \ (↑(Z i) : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint B (shift n)
        (planeRescale (c n) (width i.1 n) '' T),
          continuationDensity D (u (σ n)).map z) atTop (𝓝 0)) →
    (∀ (k : Fin m) (ψ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono ψ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ width k.castSucc (ψ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/width k.succ (ψ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let W (n : ℕ) := originalNeckProbeFootprint B (shift (ψ (κ n)))
          (planeRescale (c (ψ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop, W n ⊆ Floer.closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in W n, continuationDensity D (u (σ (ψ (κ n)))).map z) atTop (𝓝 0)) →
    ∀ {parent child : ℝ → Target}, MapsTo parent univ K → MapsTo child univ K →
      Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
      ∀ {rParent rChild : ℝ}, 0 < rParent →
      (∀ t ∈ Ioo 0 rParent,Tendsto (fun n ↦ w n (B (c n+((width (Fin.last m) n*t:ℝ):ℂ))))
        atTop (𝓝 (parent t))) →
      (∀ R ≥ rChild,Tendsto (fun n ↦ w n (B (c n+((width 0 n*R:ℝ):ℂ))))
        atTop (𝓝 (child R))) →
      ∃ (τ : ℕ → ℕ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
        ∃ _R : NativeSignedBoundaryOrderedMarkReadout B (w ∘ τ) (c ∘ τ)
          (fun k ↦ width k ∘ τ) K {v | (g.symm (q,v)).2 ∈ range j} x y Z,
        ∀ (k : Fin m) (θ : ℝ), 0 < θ →
          ∃ A₀ > 0, ∃ b₀ > 0, ∀ A ≥ A₀, ∀ b ∈ Ioo 0 b₀, ∀ᶠ n in atTop,
            let T := boundaryNeckHalfAnnulus (c (τ n)) (width k.castSucc (τ n)*A/2)
              (2*(width k.succ (τ n)*b))
            let W := originalNeckProbeFootprint B (shift (τ n)) T
            W ⊆ Floer.closedStrip ∧ volume.real T +
              (∫ z in W, continuationDensity D (u (σ (τ n))).map z) < θ := by
  classical
  dsimp only
  intro hVoid hClean parent child hPK hCK hParent hChild rParent rChild hrParent hOut hIn
  obtain ⟨τ,hτ,hOrigin,⟨R⟩⟩ := cylindrical_selected_boundary_ordered_readout_of_zero_clean_mass
    u σ hσ shift D' g hFirst hLag hClosed top hq hK hConf hData hTrace hx hy hxTr hc hcR
    hmPos width hw hw₀ hRadial Z hVoid hPK hCK hParent hChild hrParent hOut hIn
  refine ⟨τ,hτ,hOrigin,R,?_⟩
  intro k θ hθ
  have hK0 : k.succ ≠ 0 := Fin.succ_ne_zero _
  have hData' : SelectedBubbleGraphInput hω D' g u (σ ∘ τ) (shift ∘ τ)
      (closedBall q 1) K :=
    ⟨hData.graph_compact,fun n ↦ hData.graph_smooth (τ n),
      fun n ↦ hData.graph_confined (τ n),hτ.tendsto_atTop.eventually hData.native,
      hτ.tendsto_atTop.eventually hData.graph_equation,hData.tame_neighborhood⟩
  obtain ⟨f,_,hPar,b,hb,hRay⟩ := R.outer k.succ hK0
  exact cylindrical_selected_vacant_padded_half_annuli_small_mass
    u (σ ∘ τ) (shift ∘ τ) D' g hFirst hLag hClosed top hq hK
    (fun n ↦ hConf (τ n)) hData'
    (hτ.tendsto_atTop.eventually hTrace) (R.confined k.succ) (R.label k.succ hK0)
    (hc.comp hτ.tendsto_atTop) (fun n ↦ hw k.castSucc (τ n)) (fun n ↦ hw k.succ (τ n))
    ((hw₀ k.succ).comp hτ.tendsto_atTop)
    ((hRadial k.castSucc k.succ (by change k.val < k.val+1; omega)).comp hτ.tendsto_atTop)
    (fun n ↦ hcR (τ n)) hPar hb hRay
    (fun ψ d hψ hd hd₀ hSmall hLarge ↦ hClean k (τ ∘ ψ) d (hτ.comp hψ) hd hd₀ hSmall hLarge)
    hθ

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_vacant_padded_half_annuli_small_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_vacant_padded_half_annuli_small_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_ordered_readout_with_vacant_padded_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_ordered_readout_with_vacant_padded_mass
