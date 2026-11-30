module

public import JainFirst.PaperFaithful.Pearl2.TrineAxialAffineStructures
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
public import JainFirst.PaperFaithful.Pearl2.DiscWeakClosedRegularity
public import JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.DiscLinearization
import all JainFirst.DiscLinearizationTrine
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoWeakChart

/-! The varying normalized weak branch reconstructs genuine smooth
trine discs with the prescribed first evaluation and the original
integral Maslov-two class. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local notation "V" => TrineComplexCoordinates
local notation "K" => closedBall (0 : ℂ) 1
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

omit [NormedSpace ℝ T] in
private theorem eventually_inverseAffine_close (i : Fin 3) {c : T → C(K, V)}
    {c₀ : C(K, V)} (hc : Tendsto c (𝓝 0) (𝓝 c₀)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 0, ∀ z : K,
      dist ((axialAffineChart i).symm (c t z)) ((axialAffineChart i).symm (c₀ z)) < ε := by
  let ψ := axialAffineChart i
  have hψ : Continuous ψ.symm := continuousOn_univ.1 (by
    simpa only [show ψ.symm.source = ψ.target from rfl, ψ, axialAffineChart_target] using
      ψ.symm.contMDiffOn.continuousOn)
  let R := ‖c₀‖ + 1
  have hU := (isCompact_closedBall (0 : V) R).uniformContinuousOn_of_continuous hψ.continuousOn
  obtain ⟨δ, hδ, hδ₂⟩ := Metric.uniformContinuousOn_iff.1 hU ε hε
  filter_upwards [Metric.tendsto_nhds.1 hc (min δ 1) (lt_min hδ one_pos)] with t ht z
  have hz := ContinuousMap.dist_apply_le_dist (f := c t) (g := c₀) z
  have hz₀ : ‖c₀ z‖ ≤ ‖c₀‖ := c₀.norm_coe_le_norm z
  have hz₁ : ‖c t z‖ ≤ R := by
    calc
      ‖c t z‖ = ‖(c t z - c₀ z) + c₀ z‖ := by rw [sub_add_cancel]
      _ ≤ ‖c t z - c₀ z‖ + ‖c₀ z‖ := norm_add_le _ _
      _ ≤ R := by
        rw [← dist_eq_norm]
        have hd : dist (c t z) (c₀ z) ≤ 1 := hz.trans (ht.trans_le (min_le_right _ _)).le
        simpa only [R, add_comm] using add_le_add hd hz₀
  apply hδ₂ _ (mem_closedBall_zero_iff.2 hz₁) _
    (mem_closedBall_zero_iff.2 (hz₀.trans (by simp [R])))
  exact hz.trans_lt (ht.trans_le (min_le_left _ _))

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- For a smoothly varying physical target structure and prescribed
nearby first boundary point, the normalized graph-norm branch gives
an actual smooth disc in the intended integral class. Its affine maps
retain the continuous representative used by the linearization. -/
theorem exists_variableTrineFirstEvaluation_branch [CompleteSpace T] (i : Fin 3)
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ₀ : J 0 = triangleProductStructure) (hJ : ∀ t, trineProductForm.Tames (J t))
    (hCJ : ContDiff ℝ 1 (fun x : T × V ↦
      (J x.1).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x.2))
    (p : T → TrineLevel) (hp₀ : p 0 = axialBasePoint) (hp : ContMDiffAt 𝓘(ℝ, T) Iₜ 1 p 0) :
    ∃ x : T → DiscW1p V q, ContinuousAt x 0 ∧ x 0 = triangleDiscSobolev i ∧
      ∀ᶠ t in 𝓝 (0 : T), ∃ v : HolomorphicDisc triangleModel triangle (J t),
        v.val.relClass = trineDiagonalBasis i ∧ v.val.eval ⟨1, by simp⟩ = p t ∧
        markedCentreContact i (axialAffineChart i (v.val 0)) = 0 ∧
        ∀ z : K, axialAffineChart i (v.val z) = representativeL hq (x t) z := by
  let ψ := axialAffineChart i
  let Jc (x : T × V) := (J x.1).chartPushforward ψ.toOpenPartialHomeomorph x.2
  have hJc : ∀ x, Jc (0, x) = standardComplexEndomorphism := by
    intro x
    change (J 0).chartPushforward ψ.toOpenPartialHomeomorph x = _
    rw [hJ₀, axialAffineChart_productCoefficient]
  let A := discStructureCorrection Jc
  have hA := discStructureCorrection_contDiff Jc hCJ
  have hA₀ (x : V) : A (0, x) = 0 := discStructureCorrection_zero _ hJc x
  have haxial : (axialDisc i).map.val 1 = axialBasePoint.val :=
    (congrArg Subtype.val ((axialBoundary_eval i 1).symm.trans (axialBoundary_one i)))
  have hpSrc : (p 0).val ∈ ψ.source := by
    rw [hp₀, ← haxial]
    exact axialDisc_mem_axialAffineChart i 1
  have hpAx : ψ (p 0).val = triangleDiscCoordinates i 1 := by
    rw [hp₀, ← haxial]
    exact axialAffineChart_axialDisc i 1
  let a (t : T) := markedBoundaryReadout i (ψ (p t).val - triangleDiscCoordinates i 1)
  have ha₀ : a 0 = 0 := by simp [a, hpAx]
  have hpC : ContDiffAt ℝ 1 (fun t ↦ ψ (p t).val) 0 := by
    have hc := (isLagrangianEmbedding_trineLevel.isImmersion.contMDiff.of_le (by simp :
      (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffAt.comp 0 hp
    have hψ := ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hpSrc)
    exact contMDiffAt_iff_contDiffAt.1 ((hψ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp 0 hc)
  have ha : ContDiffAt ℝ 1 a 0 := (markedBoundaryReadout i).contDiff.contDiffAt.comp 0 (hpC.sub contDiffAt_const)
  obtain ⟨e, ξ, heS, he, hξ, hξC, hsol, -⟩ :=
    exists_normalizedTrineWeak_branch hq i A hA hA₀ a ha ha₀
  let x (t : T) := (e (ξ t)).val
  have hx : x 0 = triangleDiscSobolev i := by simp [x, hξ, he, triangleBoundaryDisc]
  have hxC : ContinuousAt x 0 :=
    continuous_subtype_val.continuousAt.comp
      ((e.continuousAt (by rwa [hξ])).comp hξC.continuousAt)
  let c (t : T) := representativeL hq (x t)
  have hc : Tendsto c (𝓝 0) (𝓝 (c 0)) :=
    (representativeL hq).continuous.continuousAt.tendsto.comp hxC.tendsto
  have hcAx (z : K) : c 0 z = triangleDiscCoordinates i z := by
    rw [show c 0 = representativeL hq (triangleDiscSobolev i) from congrArg _ hx]
    exact representativeL_triangleDiscSobolev hq i z
  let j : TrineLevel → TrineProduct := Subtype.val
  have hj : range j = triangle := by ext y; simp [j, triangle]
  have hclass : ∃ ε > 0, ∀ (u v : Disc triangleModel triangle),
      (∀ z ∈ closedDisc, dist (u z) (v z) < ε) → u.relClass = v.relClass := by
    rw [← hj]
    exact Disc.exists_pos_relClass_eq_of_dist_lt isLagrangianEmbedding_trineLevel.isSmoothEmbedding
  obtain ⟨ε, hε, hdist⟩ := hclass
  obtain ⟨U, hU, hU₀, hUinj⟩ := exists_markedBoundaryReadout_neighbourhood i
  have hcs : ∀ᶠ t in 𝓝 0, c t (circleInclusion 1) ∈ U := by
    have hC := (ContinuousMap.evalCLM ℝ (circleInclusion 1) : C(K, V) →L[ℝ] V).continuous
    have hb₀ : c 0 (circleInclusion 1) ∈ U := by
      rw [hcAx]
      exact hU₀
    exact (hC.continuousAt.tendsto.comp hc).eventually (hU.mem_nhds hb₀)
  have hpU₀ : ψ (p 0).val ∈ U := by rw [hpAx]; exact hU₀
  have hps : ∀ᶠ t in 𝓝 0, ψ (p t).val ∈ U := hpC.continuousAt.eventually (hU.mem_nhds hpU₀)
  have hpp : ∀ᶠ t in 𝓝 0, (p t).val ∈ ψ.source :=
    (continuous_subtype_val.continuousAt.comp hp.continuousAt).eventually (ψ.open_source.mem_nhds hpSrc)
  refine ⟨x, hxC, hx, ?_⟩
  filter_upwards [hsol, hcs, hps, hpp, eventually_inverseAffine_close i hc ε hε]
    with t ht hct hpU hpP hclose
  obtain ⟨f, hf, hw⟩ := exists_weakClosedDisc_of_parametricCR_zero hq t (x t) Jc hCJ
    (congrArg Prod.fst ht.2)
  let u := ψ.symm ∘ f
  have hfT (y : V) : y ∈ ψ.target := by simp [ψ, axialAffineChart_target]
  have hu : MapsTo u closedDisc ψ.source := fun z _ ↦ ψ.map_target (hfT (f z))
  have hb : MapsTo u discBoundary triangle := by
    intro z hz
    apply (axialAffineChart_symm_mem_triangle i (f z)).2
    have hbz := (e (ξ t)).property (⟨z, hz⟩ : Circle)
    exact (hf ⟨z, sphere_subset_closedBall hz⟩) ▸ hbz
  have hwp : IsWeakCauchyRiemannOn q closedDisc
      (fun _ ↦ (J t).chartPushforward ψ.toOpenPartialHomeomorph) (fun _ _ ↦ 0) (ψ ∘ u) :=
    hw.congr (fun z _ ↦ (ψ.right_inv (hfT (f z))).symm)
  have hactual : ∃ v : HolomorphicDisc triangleModel triangle (J t), v.val.toFun = u := by
    rw [← hj]
    exact exists_holomorphicDisc_of_chart_weakZero isLagrangianEmbedding_trineLevel (hJ t)
      ψ (by exact_mod_cast hq) ENNReal.coe_ne_top hu (by rwa [hj]) hwp
  obtain ⟨v, hv⟩ := hactual
  have hvm (z : K) : v.val z = ψ.symm (c t z) := by
    rw [hv]
    exact congrArg (fun y : V ↦ ψ.symm y) (hf z).symm
  have hco (z : K) : ψ (v.val z) = c t z := by
    calc
      ψ (v.val z) = ψ (ψ.symm (c t z)) := congrArg (fun y : TrineProduct ↦ ψ y) (hvm z)
      _ = c t z := ψ.right_inv (hfT _)
  have hB : v.val.relClass = trineDiagonalBasis i := by
    rw [← (axialDisc i).class_eq]
    apply hdist v.val (axialDisc i).map.val
    intro z hz
    have h := hclose ⟨z, hz⟩
    have hax (w : K) : ψ.symm (c 0 w) = (axialDisc i).map.val w := by
      rw [hcAx, ← axialAffineChart_axialDisc i (w : ℂ)]
      exact ψ.left_inv (axialDisc_mem_axialAffineChart i w)
    exact (hvm ⟨z, hz⟩).symm ▸ (hax ⟨z, hz⟩ ▸ h)
  have hread := normalizedTrineWeakEquation_first_readout hq i e he A hA.continuous (t, ξ t)
  rw [ht.2] at hread
  have hm : c t (circleInclusion 1) = ψ (p t).val := by
    apply hUinj _ hct _ hpU (by exact (e (ξ t)).property (1 : Circle))
    · apply (axialAffineChart_symm_mem_triangle i _).1
      change ψ.symm (ψ (p t).val) ∈ triangle
      have hψp : ψ.symm (ψ (p t).val) = (p t).val := ψ.left_inv hpP
      exact hψp.symm ▸ (p t).property
    · exact hread.symm
  have hfirst : v.val.eval ⟨1, by simp⟩ = p t := by
    apply Subtype.ext
    change v.val (circleInclusion 1 : ℂ) = (p t).val
    calc
      v.val (circleInclusion 1 : ℂ) = ψ.symm (c t (circleInclusion 1)) := hvm _
      _ = ψ.symm (ψ (p t).val) := congrArg (fun y : V ↦ ψ.symm y) hm
      _ = (p t).val := ψ.left_inv hpP
  have hcentre : markedCentreContact i (ψ (v.val 0)) = 0 := by
    let z : K := ⟨0, by simp⟩
    change markedCentreContact i (ψ (v.val (z : ℂ))) = 0
    refine (congrArg (markedCentreContact i) (hco z)).trans ?_
    exact markedCentreContact_eq_zero_of_normalizedTrineWeakEquation hq i e he A hA.continuous (t, ξ t)
      (congrArg (Prod.snd ∘ Prod.snd) ht.2)
  exact ⟨v, hB, hfirst, hcentre, hco⟩

end JainFirst.PaperFaithful.Pearl2.Incidence
