module

public import JainFirst.Unconditional.DiscNonlinear.LowerTrineRealLocus
import all JainFirst.Floer.Triangle

/-! The physical local lower-trine chart for one fixed rotation.
The first chart has its genuine infinity-chart source. The other charts
have their genuine affine sources. No geometric hypothesis on a moving
brane or on an original retained tube is inserted. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def lowerThreeRead (q : RiemannTrineProduct) : C3 :=
  (OnePoint.invChart q.1, OnePoint.affineChart q.2.1, OnePoint.affineChart q.2.2)

def lowerThreeSource (q : RiemannTrineProduct) : Prop :=
  q.1 ∈ OnePoint.invChart.source ∧ q.2.1 ∈ OnePoint.affineChart.source ∧
    q.2.2 ∈ OnePoint.affineChart.source

private theorem lowerThreeRead_unread {q : RiemannTrineProduct} (hq : lowerThreeSource q) :
    lowerRiemannPoint (lowerThreeRead q) = q := by
  refine Prod.ext (OnePoint.invChart.left_inv hq.1) (Prod.ext ?_ ?_)
  · simpa only [lowerRiemannPoint, lowerThreeRead, OnePoint.affineChart_symm_apply] using OnePoint.affineChart.left_inv hq.2.1
  · simpa only [lowerRiemannPoint, lowerThreeRead, OnePoint.affineChart_symm_apply] using OnePoint.affineChart.left_inv hq.2.2

private theorem lowerThreeRead_mdifferentiableAt {q : RiemannTrineProduct}
    (hq : lowerThreeSource q) :
    MDifferentiableAt 𝓘(ℂ,C3) 𝓘(ℂ,C3) lowerThreeRead q := by
  have hi : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.invChart q.1 :=
    mdifferentiableAt_atlas (Or.inr rfl) hq.1
  have ha : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart q.2.1 :=
    mdifferentiableAt_atlas (Or.inl rfl) hq.2.1
  have hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart q.2.2 :=
    mdifferentiableAt_atlas (Or.inl rfl) hq.2.2
  have h₁ : MDifferentiableAt 𝓘(ℂ,C3) 𝓘(ℂ) (fun p : RiemannTrineProduct ↦
      OnePoint.invChart p.1) q := by
    simp only [C3, modelWithCornersSelf_prod]
    exact hi.comp q mdifferentiableAt_fst
  have h₂ : MDifferentiableAt 𝓘(ℂ,C3) 𝓘(ℂ) (fun p : RiemannTrineProduct ↦
      OnePoint.affineChart p.2.1) q := by
    simp only [C3, modelWithCornersSelf_prod]
    exact ha.comp q mdifferentiableAt_snd.fst
  have h₃ : MDifferentiableAt 𝓘(ℂ,C3) 𝓘(ℂ) (fun p : RiemannTrineProduct ↦
      OnePoint.affineChart p.2.2) q := by
    simp only [C3, modelWithCornersSelf_prod]
    exact hb.comp q mdifferentiableAt_snd.snd
  exact h₁.prodMk_space (h₂.prodMk_space h₃)

def lowerTraceAxes (q : RiemannTrineProduct) : C3 :=
  axes (read trineDiscScale (lowerThreeRead q))

def lowerRotatedRiemann (R : Floer.TriangleRotationGroup) (p : TrineProduct) :
    RiemannTrineProduct :=
  riemannTrineToRound.symm (Floer.triangleProjectiveRotation R p)

def lowerPhysicalBlockRead (R : Floer.TriangleRotationGroup) (p : TrineProduct) : C3 :=
  lowerTraceAxes (lowerRotatedRiemann R p)

def lowerPhysicalBlockDomain (R : Floer.TriangleRotationGroup) (p : TrineProduct) : Prop :=
  let q := lowerRotatedRiemann R p
  lowerThreeSource q ∧ goodImage (lowerThreeRead q) ∧ den trineDiscScale (lowerThreeRead q) ≠ 0

/-- Domain and zero value at the actual ordered triple, using just its fixed rotation. -/
theorem lowerPhysicalBlockRead_at_centre (p : Floer.triangle) :
    lowerPhysicalBlockDomain (carryToCanonical p) p.val ∧
      lowerPhysicalBlockRead (carryToCanonical p) p.val = 0 := by
  have he := carryToCanonical_centre p
  simp only [lowerPhysicalBlockDomain, lowerPhysicalBlockRead, lowerTraceAxes, lowerRotatedRiemann, he]
  have hw : lowerThreeRead ((OnePoint.infty : OnePoint ℂ), (trineDiscScale : OnePoint ℂ),
      ((-trineDiscScale : ℂ) : OnePoint ℂ)) = base trineDiscScale := by
    simp [lowerThreeRead, base]
  rw [hw]
  refine ⟨⟨?_,goodImage_base trineDiscScale_ne_zero,?_⟩,?_⟩
  · simp [lowerThreeSource]
  · rw [den_base]
    exact mul_ne_zero (by norm_num) trineDiscScale_ne_zero
  · rw [read_base trineDiscScale_ne_zero]
    simp [axes]

/-- Nonlinear iff for the physical rotated chart, on its genuine chart set. -/
theorem lowerPhysicalBlockRead_real_iff (R : Floer.TriangleRotationGroup) {p : TrineProduct}
    (hp : lowerPhysicalBlockDomain R p) :
    p ∈ Floer.triangle ↔ realAxes (lowerPhysicalBlockRead R p) := by
  let q := lowerRotatedRiemann R p
  have hq : lowerThreeSource q := hp.1
  have h := lowerTrine_realLocus_iff hp.2.1 hp.2.2
  have he : lowerRiemannPoint (lowerThreeRead q) = q := lowerThreeRead_unread hq
  change riemannTrineToRound (lowerRiemannPoint (lowerThreeRead q)) ∈ Floer.triangle ↔
    realAxes (lowerPhysicalBlockRead R p) at h
  rw [he] at h
  change riemannTrineToRound (riemannTrineToRound.symm (Floer.triangleProjectiveRotation R p)) ∈
    Floer.triangle ↔ _ at h
  rw [Homeomorph.apply_symm_apply] at h
  refine Iff.trans ⟨fun hm ↦ Floer.mapsTo_triangleProjectiveRotation R hm, fun hm ↦ ?_⟩ h
  simpa only [Diffeomorph.symm_apply_apply] using
    (Floer.mapsTo_triangleProjectiveRotation_symm R hm)

/-- Physical pseudoholomorphicity. The source structure is the actual round
triangle product, not an arbitrarily declared complex structure on raw tube coordinates. -/
theorem lowerPhysicalBlockRead_isPseudoholomorphicAt (R : Floer.TriangleRotationGroup)
    {p : TrineProduct} (hp : lowerPhysicalBlockDomain R p) :
    IsPseudoholomorphicAt Floer.triangleProductStructure
      (SmoothAlmostComplexStructure.ofComplexManifold C3 C3) (lowerPhysicalBlockRead R) p := by
  let q := lowerRotatedRiemann R p
  have hRead : MDifferentiableAt 𝓘(ℂ,C3) 𝓘(ℂ,C3) (read trineDiscScale) (lowerThreeRead q) :=
    mdifferentiableAt_iff_differentiableAt.mpr ((smoothAt_read hp.2.2).differentiableAt (by simp))
  have hAxes : MDifferentiableAt 𝓘(ℂ,C3) 𝓘(ℂ,C3) axes (read trineDiscScale (lowerThreeRead q)) :=
    mdifferentiableAt_iff_differentiableAt.mpr ((smooth_axes.differentiable (by simp)) _)
  have hz : IsPseudoholomorphicAt
      (SmoothAlmostComplexStructure.ofComplexManifold C3 RiemannTrineProduct)
      (SmoothAlmostComplexStructure.ofComplexManifold C3 C3) lowerTraceAxes q :=
    isPseudoholomorphicAt_ofComplexManifold_iff.mpr
      (hAxes.comp q (hRead.comp q (lowerThreeRead_mdifferentiableAt hp.1)))
  let R' := Floer.triangleProjectiveRotation R
  have hR : IsPseudoholomorphicAt Floer.triangleProductStructure Floer.triangleProductStructure R' p :=
    isPseudoholomorphicAt_iff_mfderiv.2 ⟨R'.mdifferentiable (by simp) p,
      (SmoothAlmostComplexStructure.eq_pullback_iff _ _).1
        (Floer.pullback_triangleProjectiveRotation_triangleProductStructure R).symm p⟩
  have hc : IsPseudoholomorphicAt Floer.triangleProductStructure
      (SmoothAlmostComplexStructure.ofComplexManifold C3 RiemannTrineProduct)
      Floer.triangleCoordinates (R' p) :=
    isPseudoholomorphicAt_iff_mfderiv.2 ⟨Floer.triangleCoordinates.mdifferentiable (by simp) _,
      SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _⟩
  rw [show q = Floer.triangleCoordinates (R' p) from (Floer.triangleCoordinates_apply _).symm] at hz
  have he : lowerPhysicalBlockRead R = (lowerTraceAxes ∘ Floer.triangleCoordinates) ∘ R' := by
    funext y
    simp only [lowerPhysicalBlockRead, lowerRotatedRiemann, Function.comp_apply,
      Floer.triangleCoordinates_apply, R']
  rw [he]
  exact (hz.comp hc).comp hR

end JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerPhysicalBlockRead_at_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerPhysicalBlockRead_at_centre

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerPhysicalBlockRead_real_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerPhysicalBlockRead_real_iff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerPhysicalBlockRead_isPseudoholomorphicAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineTraceTwo.lowerPhysicalBlockRead_isPseudoholomorphicAt
