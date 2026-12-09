module

public import JainFirst.Unconditional.DiscNonlinear.LowerTrineGraphProduct
import all JainFirst.Floer.Triangle
import all JainFirst.Unconditional.DiscNonlinear.LowerTrinePhysicalBlock

/-! The inverse of the finite physical lower dart chart at a fixed constrained
centre. Each block uses the inverse of precisely the selected rotation, the original
infinity/affine charts, the trace-two action, and the original dart permutation. -/

@[expose] public noncomputable section

open Function Set Filter TauCeti
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

open Floer Floer.V4 Pairwise.TrineReindex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev r : ℂ := trineDiscScale

private theorem inverse_chart_target (w : C3) :
    lowerThreeSource (lowerRiemannPoint w) ∧ lowerThreeRead (lowerRiemannPoint w) = w := by
  have h₀ : w.1 ∈ (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).target := by simp
  have h₁ : w.2.1 ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).target := by simp
  have h₂ : w.2.2 ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).target := by simp
  constructor
  · exact ⟨OnePoint.invChart.map_target h₀,
      by simpa only [lowerRiemannPoint, OnePoint.affineChart_symm_apply] using OnePoint.affineChart.map_target h₁,
      by simpa only [lowerRiemannPoint, OnePoint.affineChart_symm_apply] using OnePoint.affineChart.map_target h₂⟩
  · exact Prod.ext (OnePoint.invChart.right_inv h₀)
      (Prod.ext (OnePoint.affineChart_coe _) (OnePoint.affineChart_coe _))

private theorem chart_gates_near_base :
    ∀ᶠ w : C3 in 𝓝 (base r), goodImage w ∧ den r w ≠ 0 := by
  obtain ⟨h0,h1,h2⟩ := goodImage_base trineDiscScale_ne_zero
  have h3 : den r (base r) ≠ 0 := by rw [den_base]; exact mul_ne_zero (by norm_num) trineDiscScale_ne_zero
  have a : Continuous (fun w : C3 ↦ w.2.1 - w.2.2) := by fun_prop
  have b : Continuous (fun w : C3 ↦ 1-w.1*w.2.1) := by fun_prop
  have c : Continuous (fun w : C3 ↦ 1-w.1*w.2.2) := by fun_prop
  have d : Continuous (den r) := by unfold den; fun_prop
  filter_upwards [a.continuousAt.eventually_ne h0, b.continuousAt.eventually_ne h1,
    c.continuousAt.eventually_ne h2, d.continuousAt.eventually_ne h3] with w ha hb hc hd
  exact ⟨⟨ha,hb,hc⟩,hd⟩

def lowerPhysicalBlockUndo (R : Floer.TriangleRotationGroup) (t : C3) : TrineProduct :=
  (Floer.triangleProjectiveRotation R).symm
    (riemannTrineToRound (lowerRiemannPoint (act trineDiscScale (ofAxes t))))

private theorem rotated_undo (R : Floer.TriangleRotationGroup) (t : C3) :
    lowerRotatedRiemann R (lowerPhysicalBlockUndo R t) = lowerRiemannPoint (act r (ofAxes t)) := by
  simp only [lowerRotatedRiemann, lowerPhysicalBlockUndo, Diffeomorph.apply_symm_apply,
    Homeomorph.symm_apply_apply]

private theorem rotated_injective (R : Floer.TriangleRotationGroup) :
    Injective (lowerRotatedRiemann R) :=
  riemannTrineToRound.symm.injective.comp (Floer.triangleProjectiveRotation R).injective

private theorem physical_block_germs (p : Floer.triangle) :
    let R := carryToCanonical p
    (∀ᶠ y : TrineProduct in 𝓝 p.val, lowerPhysicalBlockUndo R (lowerPhysicalBlockRead R y) = y) ∧
    (∀ᶠ t : C3 in 𝓝 0, lowerPhysicalBlockDomain R (lowerPhysicalBlockUndo R t) ∧
      lowerPhysicalBlockRead R (lowerPhysicalBlockUndo R t) = t) := by
  let R := carryToCanonical p
  let q := lowerRotatedRiemann R
  let b := base r
  have hb : q p.val = lowerRiemannPoint b := by
    simpa [q,R,lowerRotatedRiemann,lowerRiemannPoint,b,base] using carryToCanonical_centre p
  have hq : Continuous q := riemannTrineToRound.symm.continuous.comp
    (Floer.triangleProjectiveRotation R).continuous
  have hs : IsOpen {z | lowerThreeSource z} :=
    (OnePoint.invChart.open_source.preimage continuous_fst).inter
      ((OnePoint.affineChart.open_source.preimage (continuous_fst.comp continuous_snd)).inter
        (OnePoint.affineChart.open_source.preimage (continuous_snd.comp continuous_snd)))
  have hsq : lowerThreeSource (q p.val) := hb.symm ▸ (inverse_chart_target b).1
  have hc : ContinuousAt (lowerThreeRead ∘ q) p.val :=
    (lowerThreeRead_mdifferentiableAt hsq).continuousAt.comp hq.continuousAt
  have hb' : (lowerThreeRead ∘ q) p.val = b := by
    rw [comp_apply,hb]; exact (inverse_chart_target b).2
  have hwt : Tendsto (lowerThreeRead ∘ q) (𝓝 p.val) (𝓝 b) := hb' ▸ hc.tendsto
  have h0 : ofAxes (0:C3) = 0 := by simp [ofAxes]
  have hft : Tendsto ofAxes (𝓝 0) (𝓝 (0:C3)) := by
    simpa only [h0] using (smooth_ofAxes.continuous.continuousAt (x := (0:C3))).tendsto
  have hat : Tendsto (act r) (𝓝 (0:C3)) (𝓝 b) := by
    simpa only [act_zero,b] using (smoothAt_act (good_zero r)).continuousAt.tendsto
  constructor
  · filter_upwards [hq.continuousAt.tendsto (hs.mem_nhds hsq),
      hwt ((inverse_germs r trineDiscScale_ne_zero).2)] with y hy hact
    apply rotated_injective R
    rw [rotated_undo]
    change lowerRiemannPoint (act r (ofAxes (axes (read r (lowerThreeRead (q y)))))) = q y
    rw [ofAxes_axes,show act r (read r (lowerThreeRead (q y))) = lowerThreeRead (q y) from hact]
    exact lowerThreeRead_unread hy
  · filter_upwards [hft ((inverse_germs r trineDiscScale_ne_zero).1),
      (hat.comp hft) chart_gates_near_base] with t ht hw
    have H := inverse_chart_target (act r (ofAxes t))
    constructor
    · change lowerThreeSource (lowerRotatedRiemann R _) ∧ goodImage (lowerThreeRead _) ∧ den r (lowerThreeRead _) ≠ 0
      rw [rotated_undo,H.2]
      exact ⟨H.1,hw⟩
    · change axes (read r (lowerThreeRead (lowerRotatedRiemann R _))) = t
      rw [rotated_undo,H.2,show read r (act r (ofAxes t)) = ofAxes t from ht,axes_ofAxes]

private theorem blockUndo_mdiff_zero (R : Floer.TriangleRotationGroup) :
    MDifferentiableAt 𝓘(ℝ,C3) Floer.triangleModel (lowerPhysicalBlockUndo R) 0 := by
  have hp : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ,C3) ω lowerRiemannPoint := by
    have h₀ : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ω (fun w : C3 ↦ OnePoint.invChart.symm w.1) :=
      OnePoint.contMDiff_invChart_symm.comp (show ContDiff ℂ ω (fun w : C3 ↦ w.1) by fun_prop).contMDiff
    have h₁ : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ω (fun w : C3 ↦ (w.2.1 : OnePoint ℂ)) :=
      OnePoint.contMDiff_coe.comp (show ContDiff ℂ ω (fun w : C3 ↦ w.2.1) by fun_prop).contMDiff
    have h₂ : ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ) ω (fun w : C3 ↦ (w.2.2 : OnePoint ℂ)) :=
      OnePoint.contMDiff_coe.comp (show ContDiff ℂ ω (fun w : C3 ↦ w.2.2) by fun_prop).contMDiff
    change ContMDiff 𝓘(ℂ,C3) 𝓘(ℂ,ℂ × (ℂ × ℂ)) ω _
    rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    exact h₀.prodMk (h₁.prodMk h₂)
  have hs : DifferentiableAt ℂ (act r ∘ ofAxes) 0 :=
    (show DifferentiableAt ℂ (act r) (ofAxes 0) by
      rw [show ofAxes (0:C3) = 0 by simp [ofAxes]]
      exact (smoothAt_act (good_zero r)).differentiableAt (by simp)).comp 0
      (smooth_ofAxes.differentiable (by simp) _)
  have he : (fun z : RiemannTrineProduct ↦ riemannTrineToRound z) = Floer.triangleCoordinates.symm := by
    funext z
    apply Floer.triangleCoordinates.injective
    exact (Floer.triangleCoordinates_apply _).trans ((riemannTrineToRound.symm_apply_apply z).trans
      (Floer.triangleCoordinates.apply_symm_apply z).symm)
  have hpR : ContMDiff 𝓘(ℝ,C3) 𝓘(ℝ,C3) ω lowerRiemannPoint := by
    simpa only [modelWithCornersSelf_restrictScalars] using hp.restrictScalars ℝ
  have hsR : MDifferentiableAt 𝓘(ℝ,C3) 𝓘(ℝ,C3) (act r ∘ ofAxes) 0 :=
    mdifferentiableAt_iff_differentiableAt.mpr (hs.restrictScalars ℝ)
  have hc := (hpR.mdifferentiable (by simp) _).comp 0 hsR
  have h := (Floer.triangleProjectiveRotation R).symm.mdifferentiable (by simp)
      (riemannTrineToRound (lowerRiemannPoint ((act r ∘ ofAxes) 0)))
  have hr : MDifferentiable 𝓘(ℝ,C3) Floer.triangleModel (fun z ↦ riemannTrineToRound z) := by
    rw [he]; exact Floer.triangleCoordinates.symm.mdifferentiable (by simp)
  exact h.comp 0 ((hr _).comp 0 hc)

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
  (φ : ∀ i, Fin 3 ≃ G.Incident i)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ι" => PSS.vertexDartEquiv G φ

def lowerGraphUndo (x : P) (hx : x ∈ G.vertexConstraint) (t : V → C3) : P :=
  PSS.blockAssemble ι (fun i ↦ toPi (lowerPhysicalBlockUndo
    (carryToCanonical (originalLowerBlock φ x hx i)) (t i)))

private theorem graphUndo_mdiff_zero (x : P) (hx : x ∈ G.vertexConstraint) :
    MDifferentiableAt 𝓘(ℝ,V → C3) Iₛ (lowerGraphUndo φ x hx) 0 := by
  apply mdifferentiableAt_pi_iff.mpr
  intro d
  let i := ((PSS.vertexDartEquiv G φ).symm d).1
  let j := ((PSS.vertexDartEquiv G φ).symm d).2
  let R := carryToCanonical (originalLowerBlock φ x hx i)
  have hi : MDifferentiableAt 𝓘(ℝ,V → C3) 𝓘(ℝ,C3) (fun u : V → C3 ↦ u i) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ C3) i).differentiableAt.mdifferentiableAt
  let ev : (V → C3) → C3 := fun u ↦ u i
  have h₁ : MDifferentiableAt 𝓘(ℝ,V → C3) Floer.triangleModel ((lowerPhysicalBlockUndo R) ∘ ev) 0 :=
    (blockUndo_mdiff_zero R).comp (f := ev) (0 : V → C3) hi
  have h₂ : MDifferentiableAt 𝓘(ℝ,V → C3) (sphereProductModel (Fin 3))
      (toPi ∘ ((lowerPhysicalBlockUndo R) ∘ ev)) 0 :=
    (contMDiff_toPi.mdifferentiable (by simp) _).comp 0 h₁
  exact mdifferentiableAt_pi_iff.mp h₂ j

/-- Both inverse identities for the actual physical product chart, together
with true chart membership for the inverse. -/
theorem lowerGraph_original_inverse_germs (x : P) (hx : x ∈ G.vertexConstraint) :
    let F := lowerGraphRead φ x hx; let N := lowerGraphUndo φ x hx
    (∀ᶠ y in 𝓝 x, N (F y) = y) ∧
    (∀ᶠ t in 𝓝 0, lowerGraphDomain φ x hx (N t) ∧ F (N t) = t) := by
  let ℓ := lowerOriginalDartTriple φ
  let p := originalLowerBlock φ x hx
  let R := fun i ↦ carryToCanonical (p i)
  let N := lowerGraphUndo φ x hx
  have he (i : V) (t : V → C3) :
      ℓ i (N t) = lowerPhysicalBlockUndo (R i) (t i) := by
    change toTuple (PSS.blockRestrict ι i (PSS.blockAssemble ι _)) = _
    rw [PSS.blockRestrict_assemble,toTuple_toPi]
  constructor
  · have H (i : V) : ∀ᶠ y in 𝓝 x,
        lowerPhysicalBlockUndo (R i) (lowerPhysicalBlockRead (R i) (ℓ i y)) = ℓ i y := by
      have hc := contMDiff_toTuple.continuous.comp (PSS.continuous_blockRestrict ι i)
      exact hc.continuousAt.tendsto ((physical_block_germs (p i)).1)
    filter_upwards [Filter.eventually_all.mpr H] with y hy
    change PSS.blockAssemble ι (fun i ↦ toPi _) = y
    calc
      _ = PSS.blockAssemble ι (fun i ↦ PSS.blockRestrict ι i y) := by
        apply congrArg (PSS.blockAssemble ι)
        funext i
        rw [show lowerPhysicalBlockUndo (R i) (lowerGraphRead φ x hx y i) = ℓ i y from hy i]
        exact toPi_toTuple _
      _ = y := PSS.blockAssemble_restrict ι y
  · have H (i : V) : ∀ᶠ t : V → C3 in 𝓝 0,
        lowerPhysicalBlockDomain (R i) (lowerPhysicalBlockUndo (R i) (t i)) ∧
          lowerPhysicalBlockRead (R i) (lowerPhysicalBlockUndo (R i) (t i)) = t i := by
      have hei : Tendsto (fun t : V → C3 ↦ t i) (𝓝 0) (𝓝 (0:C3)) :=
        (continuous_apply i).continuousAt.tendsto
      exact hei.eventually ((physical_block_germs (p i)).2)
    filter_upwards [Filter.eventually_all.mpr H] with t ht
    constructor
    · intro i
      change lowerPhysicalBlockDomain (R i) (ℓ i (N t))
      rw [he]; exact (ht i).1
    · funext i
      change lowerPhysicalBlockRead (R i) (ℓ i (N t)) = _
      rw [he]; exact (ht i).2

/-- The actual inverse sends precisely the real product slice to the vertex
constraint near zero; combined with the other inverse germ this is onto locally. -/
theorem lowerGraphUndo_real_iff_near (x : P) (hx : x ∈ G.vertexConstraint) :
    ∀ᶠ t in 𝓝 0, lowerGraphUndo φ x hx t ∈ G.vertexConstraint ↔ ∀ i, realAxes (t i) := by
  filter_upwards [(lowerGraph_original_inverse_germs φ x hx).2] with t ht
  rw [lowerGraphRead_real_iff φ x hx ht.1,ht.2]

/-- The derivative on the entire original dart tangent is invertible. No
dimension inference, injectivity hypothesis, or extra brane map is needed. -/
theorem lowerGraphRead_mfderiv_invertible (x : P) (hx : x ∈ G.vertexConstraint) :
    (mfderiv Iₛ 𝓘(ℝ,V → C3) (lowerGraphRead φ x hx) x).IsInvertible := by
  let F := lowerGraphRead φ x hx
  let N := lowerGraphUndo φ x hx
  have H := lowerGraph_original_inverse_germs φ x hx
  have hF0 : F x = 0 := (lowerGraphRead_at_centre φ x hx).2
  have hl : N ∘ F =ᶠ[𝓝 x] id := H.1
  have hr0 : F ∘ N =ᶠ[𝓝 (0:V → C3)] id := H.2.mono fun _ h ↦ h.2
  have hr : F ∘ N =ᶠ[𝓝 (F x)] id := hF0.symm ▸ hr0
  have hn : N (F x) = x := hl.eq_of_nhds
  have hF : MDifferentiableAt Iₛ 𝓘(ℝ,V → C3) F x :=
    (lowerGraphRead_isPseudoholomorphicAt φ x hx (lowerGraphRead_at_centre φ x hx).1).mdifferentiableAt
  have hN : MDifferentiableAt 𝓘(ℝ,V → C3) Iₛ N (F x) := hF0.symm ▸ graphUndo_mdiff_zero φ x hx
  let e : TangentSpace Iₛ x ≃L[ℝ] TangentSpace 𝓘(ℝ,V → C3) (F x) := {
    toFun := mfderiv Iₛ 𝓘(ℝ,V → C3) F x
    invFun := mfderiv 𝓘(ℝ,V → C3) Iₛ N (F x)
    left_inv := by
      apply ContinuousLinearMap.leftInverse_of_comp
      rw [← mfderiv_id,hl.symm.mfderiv_eq]
      exact (mfderiv_comp _ hN hF).symm
    right_inv := by
      apply ContinuousLinearMap.rightInverse_of_comp
      rw [← mfderiv_id,hr.symm.mfderiv_eq]
      have hF' : MDifferentiableAt Iₛ 𝓘(ℝ,V → C3) F (N (F x)) := hn.symm ▸ hF
      rw [mfderiv_comp _ hF' hN,hn]
      rfl
    continuous_toFun := (mfderiv Iₛ 𝓘(ℝ,V → C3) F x).cont
    continuous_invFun := (mfderiv 𝓘(ℝ,V → C3) Iₛ N (F x)).cont
    map_add' := fun a b ↦ map_add _ _ _
    map_smul' := by intros; simp }
  exact ⟨e,rfl⟩

end JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerGraph_original_inverse_germs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerGraph_original_inverse_germs

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerGraphUndo_real_iff_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerGraphUndo_real_iff_near

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerGraphRead_mfderiv_invertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerGraphRead_mfderiv_invertible
