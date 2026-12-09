module

public import JainFirst.DiscSobolev
public import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import all JainFirst.DiscSobolev
import all TauCeti.Analysis.Sobolev.GraphStep.Basic

/-!
# Smooth superposition on the disc Sobolev graph

For `p > 2`, the continuous representative controls the coefficients in the weak chain
rule. Compact-domain superposition controls those coefficients in the uniform norm, and
bounded multiplication then controls the weak derivative in `Lᵖ`. This proves `C¹`
regularity in the graph norm for domain-dependent `C²` nonlinearities.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal NNReal ContDiff

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

private abbrev K := closedBall (0 : ℂ) 1

private theorem contDiff_closedSubmodule {D F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Submodule ℝ F} (hS : IsClosed (S : Set F)) {f : D → S}
    (hf : ContDiff ℝ 1 (fun x ↦ (f x : F))) : ContDiff ℝ 1 f := by
  have hq := hf.ftaylorSeries
  obtain ⟨q, hq'⟩ := S.subtypeₗᵢ.exists_hasFTaylorSeriesUpTo_of_comp hq
    (fun m hm x v ↦ by
      exact ⟨⟨_, hq.apply_mem_of_range_subset hS
        (by rintro _ ⟨x, rfl⟩; exact (f x).2) m hm x v⟩, rfl⟩)
  exact hq'.contDiff

section ContinuousFields

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def extendField (f : C(K, F)) (z : ℂ) : F := by
  classical
  exact if hz : z ∈ K then f ⟨z, hz⟩ else 0

omit [NormedSpace ℝ F] in
private theorem continuousOn_extendField (f : C(K, F)) :
    ContinuousOn (extendField f) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  funext z
  exact dite_eq_left z.2

omit [NormedSpace ℝ F] in
private theorem memLp_extendField (f : C(K, F)) (q : ℝ≥0∞) :
    MemLp (extendField f) q discMeasure :=
  (continuousOn_extendField f).memLp_restrict_of_subset_isCompact
    (isCompact_closedBall _ _) disc.isOpen.measurableSet ball_subset_closedBall q

private instance : IsFiniteMeasure discMeasure :=
  isFiniteMeasure_restrict.2 ((measure_mono (ball_subset_closedBall :
    (disc : Set ℂ) ⊆ K)).trans_lt (isCompact_closedBall (0 : ℂ) 1).measure_lt_top).ne

private def fieldLpL (q : ℝ≥0∞) [Fact (1 ≤ q)] : C(K, F) →L[ℝ] DiscLp F q :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_extendField f q).toLp _
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_extendField (f + g) q).coeFn_toLp,
          (memLp_extendField f q).coeFn_toLp, (memLp_extendField g q).coeFn_toLp,
          Lp.coeFn_add ((memLp_extendField f q).toLp _)
            ((memLp_extendField g q).toLp _)] with z hfg hf hg hsum
        rw [hfg, hsum, Pi.add_apply, hf, hg]
        simp only [extendField]
        split <;> simp
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_extendField (c • f) q).coeFn_toLp,
          (memLp_extendField f q).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_extendField f q).toLp _)] with z hcf hf hsmul
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf]
        simp only [extendField]
        split <;> simp }
    ((measureUnivNNReal discMeasure : ℝ) ^ q.toReal⁻¹) fun f ↦ by
      change ‖(memLp_extendField f q).toLp _‖ ≤ _
      apply Lp.norm_le_of_ae_bound (norm_nonneg f)
      filter_upwards [(memLp_extendField f q).coeFn_toLp,
        ae_restrict_mem disc.isOpen.measurableSet] with z hf hz
      rw [hf, extendField, dite_eq_left (ball_subset_closedBall hz)]
      exact f.norm_coe_le_norm _

private theorem fieldLpL_ae (q : ℝ≥0∞) [Fact (1 ≤ q)] (f : C(K, F)) :
    fieldLpL q f =ᵐ[discMeasure] extendField f :=
  (memLp_extendField f q).coeFn_toLp

private def applyFieldL {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    C(K, F →L[ℝ] G) →L[ℝ] DiscLp F q →L[ℝ] DiscLp G q :=
  (Lp.operatorMultiplication q).comp (fieldLpL ∞)

private theorem applyFieldL_ae {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : C(K, F →L[ℝ] G)) (v : DiscLp F q) :
    applyFieldL q A v =ᵐ[discMeasure] fun z ↦ extendField A z (v z) := by
  filter_upwards [Lp.operatorMultiplication_ae (fieldLpL ∞ A) v, fieldLpL_ae ∞ A]
    with z hz hA
  simpa only [applyFieldL, ContinuousLinearMap.comp_apply, hA] using hz

end ContinuousFields

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

private def graphRepresentative (hp : 2 < p) (u : DiscW1p E p) : C(K, ℂ × E) :=
  (⟨fun z ↦ ((z : ℂ), 0), by fun_prop⟩ : C(K, ℂ × E)) +
    ContinuousLinearMap.compLeftContinuous ℝ K
      (ContinuousLinearMap.inr ℝ ℂ E) (representativeL hp u)

private theorem graphRepresentative_apply (hp : 2 < p) (u : DiscW1p E p) (z : K) :
    graphRepresentative hp u z = ((z : ℂ), representativeL hp u z) := by
  simp [graphRepresentative, ContinuousLinearMap.compLeftContinuous_apply,
    AddMonoidHom.compLeftContinuous_apply]

private theorem contDiff_graphRepresentative (hp : 2 < p) :
    ContDiff ℝ 1 (graphRepresentative (E := E) hp) :=
  contDiff_const.add ((ContinuousLinearMap.compLeftContinuous ℝ K
    (ContinuousLinearMap.inr ℝ ℂ E)).contDiff.comp
      (representativeL (E := E) (q := p) hp).contDiff)

private def composeField {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hp : 2 < p) (g : ℂ × E → G) (hg : Continuous g) (u : DiscW1p E p) : C(K, G) :=
  (⟨g, hg⟩ : C(ℂ × E, G)).comp (graphRepresentative hp u)

private theorem contDiff_composeField {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hp : 2 < p) {g : ℂ × E → G} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (composeField hp g hg.continuous) :=
  (ContinuousMap.contDiff_postcomp 1 ⟨g, hg.continuous⟩ hg).comp
    (contDiff_graphRepresentative hp)

private def firstJetL : (ℂ × E →L[ℝ] F) →L[ℝ] (ℂ →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ ℂ (ℂ × E) F).flip (ContinuousLinearMap.inl ℝ ℂ E)

private def secondJetL :
    (ℂ × E →L[ℝ] F) →L[ℝ] (ℂ →L[ℝ] E) →L[ℝ] (ℂ →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ ℂ E F).comp
    ((ContinuousLinearMap.compL ℝ E (ℂ × E) F).flip (ContinuousLinearMap.inr ℝ ℂ E))

omit [CompleteSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
  [FiniteDimensional ℝ F] in
private theorem contDiff_firstJetL :
    ContDiff ℝ 1 (firstJetL (E := E) (F := F) : (ℂ × E →L[ℝ] F) → (ℂ →L[ℝ] F)) :=
  ContinuousLinearMap.contDiff _

omit [CompleteSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
  [FiniteDimensional ℝ F] in
private theorem contDiff_secondJetL : ContDiff ℝ 1
    (secondJetL (E := E) (F := F) :
      (ℂ × E →L[ℝ] F) → (ℂ →L[ℝ] E) →L[ℝ] (ℂ →L[ℝ] F)) :=
  ContinuousLinearMap.contDiff _

private def composeValue (hp : 2 < p) (g : ℂ × E → F) (hg : ContDiff ℝ 2 g)
    (u : DiscW1p E p) : DiscLp F p :=
  fieldLpL p (composeField hp g hg.continuous u)

private def composeDerivative (hp : 2 < p) (g : ℂ × E → F) (hg : ContDiff ℝ 2 g)
    (u : DiscW1p E p) : DiscLp (ℂ →L[ℝ] F) p :=
  fieldLpL p (composeField hp (fun x ↦ firstJetL (fderiv ℝ g x))
    ((contDiff_firstJetL (E := E) (F := F)).continuous.comp
      (hg.continuous_fderiv (by norm_num))) u) +
  applyFieldL p (composeField hp (fun x ↦ secondJetL (fderiv ℝ g x))
    ((contDiff_secondJetL (E := E) (F := F)).continuous.comp
      (hg.continuous_fderiv (by norm_num))) u) (derivativeL u)

omit [CompleteSpace F] [FiniteDimensional ℝ F] in
private theorem composeValue_ae (hp : 2 < p) (g : ℂ × E → F) (hg : ContDiff ℝ 2 g)
    (u : DiscW1p E p) :
    composeValue hp g hg u =ᵐ[discMeasure] fun z ↦ g (z, extendField (representativeL hp u) z) := by
  filter_upwards [fieldLpL_ae p (composeField hp g hg.continuous u),
    ae_restrict_mem disc.isOpen.measurableSet] with z hz hmem
  simpa only [composeValue, extendField, dite_eq_left (ball_subset_closedBall hmem),
    composeField, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    graphRepresentative_apply] using hz

omit [CompleteSpace F] [FiniteDimensional ℝ F] in
private theorem composeDerivative_ae (hp : 2 < p) (g : ℂ × E → F)
    (hg : ContDiff ℝ 2 g) (u : DiscW1p E p) :
    composeDerivative hp g hg u =ᵐ[discMeasure] fun z ↦
      (fderiv ℝ g (z, extendField (representativeL hp u) z)).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod (derivativeL u z)) := by
  let A := composeField hp (fun x ↦ firstJetL (E := E) (F := F) (fderiv ℝ g x))
    ((contDiff_firstJetL (E := E) (F := F)).continuous.comp
      (hg.continuous_fderiv (by norm_num))) u
  let B := composeField hp (fun x ↦ secondJetL (E := E) (F := F) (fderiv ℝ g x))
    ((contDiff_secondJetL (E := E) (F := F)).continuous.comp
      (hg.continuous_fderiv (by norm_num))) u
  change (fieldLpL p A + applyFieldL p B (derivativeL u)) =ᵐ[discMeasure] _
  filter_upwards [Lp.coeFn_add (fieldLpL p A) (applyFieldL p B (derivativeL u)),
    fieldLpL_ae p A, applyFieldL_ae p B (derivativeL u),
    ae_restrict_mem disc.isOpen.measurableSet] with z hsum hz₁ hz₂ hmem
  rw [hsum, Pi.add_apply, hz₁, hz₂]
  simp only [A, B, extendField, dite_eq_left (ball_subset_closedBall hmem), composeField,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, graphRepresentative_apply]
  ext v
  change (fderiv ℝ g _) (v, 0) + (fderiv ℝ g _) (0, derivativeL u z v) =
    (fderiv ℝ g _) (v, derivativeL u z v)
  rw [← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

omit [FiniteDimensional ℝ F] in
private theorem weak_compose (hp : 2 < p) (g : ℂ × E → F) (hg : ContDiff ℝ 2 g)
    (u : DiscW1p E p) :
    HasWeakFDerivOn volume disc (composeValue hp g hg u) (composeDerivative hp g hg u) := by
  obtain ⟨w, hw, hu, hrep⟩ := exists_continuousOn_representative hp u
  have hweak := ((hasWeakFDerivOn u).congr_ae hu).contDiffOn_comp_graph
    (hw.mono ball_subset_closedBall) isOpen_univ
    (hg.of_le (by norm_num)).contDiffOn (fun _ _ ↦ mem_univ _)
  have hr : extendField (representativeL hp u) =ᵐ[discMeasure] w := by
    filter_upwards [ae_restrict_mem disc.isOpen.measurableSet] with z hz
    rw [extendField, dite_eq_left (ball_subset_closedBall hz)]
    exact hrep _
  refine (hweak.congr_ae ?_).congr_ae_deriv ?_
  · exact (composeValue_ae hp g hg u |>.trans (hr.mono fun z hz ↦ by simp only [hz])).symm
  · exact (composeDerivative_ae hp g hg u |>.trans
      (hr.mono fun z hz ↦ by simp only [hz])).symm

/-- Domain-dependent superposition by a `C²` map on the disc Sobolev graph. -/
def discCompose (hp : 2 < p) (g : ℂ × E → F) (hg : ContDiff ℝ 2 g)
    (u : DiscW1p E p) : DiscW1p F p :=
  ofWeakFDeriv (composeValue hp g hg u) (composeDerivative hp g hg u)
    (weak_compose hp g hg u)

omit [FiniteDimensional ℝ F] in
/-- The value of superposition is the pointwise composition almost everywhere. -/
theorem valueL_discCompose_ae (hp : 2 < p) (g : ℂ × E → F) (hg : ContDiff ℝ 2 g)
    (u : DiscW1p E p) :
    valueL (discCompose hp g hg u) =ᵐ[discMeasure] fun z ↦ g (z, valueL u z) := by
  rw [discCompose, valueL_ofWeakFDeriv]
  filter_upwards [composeValue_ae hp g hg u, representativeL_ae hp u,
    ae_restrict_mem disc.isOpen.measurableSet] with z hz hrep hmem
  rw [hz, extendField, dite_eq_left (ball_subset_closedBall hmem), hrep hmem]

omit [FiniteDimensional ℝ F] in
/-- The weak derivative of superposition obeys the domain-dependent chain rule. -/
theorem derivativeL_discCompose_ae (hp : 2 < p) (g : ℂ × E → F)
    (hg : ContDiff ℝ 2 g) (u : DiscW1p E p) :
    derivativeL (discCompose hp g hg u) =ᵐ[discMeasure] fun z ↦
      (fderiv ℝ g (z, valueL u z)).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod (derivativeL u z)) := by
  rw [discCompose, derivativeL_ofWeakFDeriv]
  filter_upwards [composeDerivative_ae hp g hg u, representativeL_ae hp u,
    ae_restrict_mem disc.isOpen.measurableSet] with z hz hrep hmem
  rw [hz, extendField, dite_eq_left (ball_subset_closedBall hmem), hrep hmem]

/-- Superposition acts pointwise on the entire closed-disc Morrey representative. -/
theorem representativeL_discCompose (hp : 2 < p) (g : ℂ × E → F)
    (hg : ContDiff ℝ 2 g) (u : DiscW1p E p) (z : closedBall (0 : ℂ) 1) :
    representativeL hp (discCompose hp g hg u) z = g (z, representativeL hp u z) := by
  obtain ⟨w, hw, hu, hrep⟩ := exists_continuousOn_representative hp u
  have hv : valueL (discCompose hp g hg u) =ᵐ[discMeasure] fun z ↦ g (z, w z) :=
    (valueL_discCompose_ae hp g hg u).trans (hu.mono fun z hz ↦ by simp only [hz])
  rw [representativeL_eq_of_ae_eq hp _
    (hg.continuous.comp_continuousOn (continuousOn_id.prodMk hw)) hv, hrep]
  rfl

omit [FiniteDimensional ℝ F] in
/-- Domain-dependent `C²` superposition is `C¹` in the full Sobolev graph norm. -/
theorem contDiff_discCompose (hp : 2 < p) (g : ℂ × E → F) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (discCompose hp g hg) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hV : ContDiff ℝ 1 (composeValue hp g hg) :=
    (fieldLpL (F := F) p).contDiff.comp
      (contDiff_composeField hp (hg.of_le (by norm_num)))
  have h₁ := contDiff_composeField hp ((contDiff_firstJetL (E := E) (F := F)).comp hD)
  have h₂ := contDiff_composeField hp ((contDiff_secondJetL (E := E) (F := F)).comp hD)
  have hBilin : ContDiff ℝ 1
      (applyFieldL p : C(K, (ℂ →L[ℝ] E) →L[ℝ] (ℂ →L[ℝ] F)) →
        DiscLp (ℂ →L[ℝ] E) p →L[ℝ] DiscLp (ℂ →L[ℝ] F) p) :=
    ContinuousLinearMap.contDiff _
  have hDer : ContDiff ℝ 1 (composeDerivative hp g hg) :=
    ((fieldLpL (F := ℂ →L[ℝ] F) p).contDiff.comp h₁).add
      ((hBilin.comp h₂).clm_apply
        (derivativeL (E := E) (p := (p : ℝ≥0∞))).contDiff)
  apply contDiff_closedSubmodule
    (weakDerivStepSubmodule volume disc p (ContinuousLinearMap.id ℝ (DiscLp F p))).isClosed
  let J := WithLp.prodContinuousLinearEquiv 2 ℝ (DiscLp F p) (DiscLp (ℂ →L[ℝ] F) p)
  change ContDiff ℝ 1 (fun u ↦ J.symm (composeValue hp g hg u, composeDerivative hp g hg u))
  exact J.symm.contDiff.comp (hV.prodMk hDer)

private theorem representativeL_injective_real (hp : 2 < p) :
    Function.Injective (representativeL (E := E) hp) := by
  intro u v huv
  apply valueL_injective
  apply Lp.ext
  filter_upwards [representativeL_ae hp u, representativeL_ae hp v,
    ae_restrict_mem disc.isOpen.measurableSet] with z hu hv hz
  rw [← hu hz, ← hv hz, huv]

/-- Superposition preserving zero on the closed disc preserves the zero Sobolev field. -/
theorem discCompose_zero (hp : 2 < p) (g : ℂ × E → F) (hg : ContDiff ℝ 2 g)
    (hzero : ∀ z ∈ closedBall (0 : ℂ) 1, g (z, 0) = 0) :
    discCompose hp g hg 0 = 0 := by
  apply representativeL_injective_real hp
  ext z
  simp only [representativeL_discCompose, map_zero, ContinuousMap.zero_apply]
  exact hzero z z.2

/-- The pointwise normalization of a `C²` superposition gives the identity derivative in
the Sobolev graph norm. -/
theorem hasFDerivAt_discCompose_zero (hp : 2 < p) (g : ℂ × E → E)
    (hg : ContDiff ℝ 2 g)
    (hnorm : ∀ z ∈ closedBall (0 : ℂ) 1,
      HasFDerivAt (fun v ↦ g (z, v)) (ContinuousLinearMap.id ℝ E) 0) :
    HasFDerivAt (discCompose hp g hg) (ContinuousLinearMap.id ℝ (DiscW1p E p)) 0 := by
  have hd := ((contDiff_discCompose hp g hg).differentiable one_ne_zero) 0
  have he : fderiv ℝ (discCompose hp g hg) 0 = ContinuousLinearMap.id ℝ (DiscW1p E p) := by
    apply ContinuousLinearMap.ext
    intro u
    apply representativeL_injective_real hp
    ext z
    let R := (ContinuousMap.evalCLM ℝ z).comp (representativeL (E := E) hp)
    have h₁ := R.hasFDerivAt.comp 0 hd.hasFDerivAt
    have hz : HasFDerivAt (fun v ↦ g (z, v)) (ContinuousLinearMap.id ℝ E) (R 0) := by
      simpa only [map_zero] using hnorm z z.2
    have h₂ := hz.comp 0 R.hasFDerivAt
    have hEq : (fun u ↦ R (discCompose hp g hg u)) = fun u ↦ g (z, R u) := by
      funext u
      exact representativeL_discCompose hp g hg u z
    have h := h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun u ↦ congrFun hEq u))
    exact DFunLike.congr_fun h u
  rw [← he]
  exact hd.hasFDerivAt

end JainFirst.DiscSobolev
