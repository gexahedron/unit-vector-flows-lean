module

public import JainFirst.Pairwise.TrineAmbientArcs
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

@[expose] public section

/-! The second clean circle is obtained by the actual symplectic permutation
of the second and third sphere factors. This is separate from the two angle
branches used for the positive and negative arcs on one clean circle. -/

noncomputable section
open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual smooth involution exchanging the last two round sphere factors. -/
def swapLast : TrineProduct ≃ₘ⟮I₃,I₃⟯ TrineProduct :=
  (Diffeomorph.refl (𝓡 2) UnitSphere ∞).prodCongr
    (Diffeomorph.prodComm (𝓡 2) (𝓡 2) UnitSphere UnitSphere ∞)

@[simp] theorem swapLast_apply (p : TrineProduct) : swapLast p = (p.1,(p.2.2,p.2.1)) := rfl

@[simp] theorem swapLast_twice (p : TrineProduct) : swapLast (swapLast p) = p := rfl

/-- The native derivative of the native sphere-factor permutation. -/
theorem swapLast_derivative (p : TrineProduct) (v : TangentSpace I₃ p) :
    mfderiv I₃ I₃ swapLast p v = (v.1,(v.2.2,v.2.1)) := by
  change mfderiv I₃ I₃ (fun x : TrineProduct ↦
    (x.1,((Prod.snd ∘ Prod.snd) x,(Prod.fst ∘ Prod.snd) x))) p v = _
  rw [mfderiv_prodMk mdifferentiableAt_fst
    ((mdifferentiableAt_snd.comp p mdifferentiableAt_snd).prodMk
      (mdifferentiableAt_fst.comp p mdifferentiableAt_snd)),
    mfderiv_prodMk (mdifferentiableAt_snd.comp p mdifferentiableAt_snd)
      (mdifferentiableAt_fst.comp p mdifferentiableAt_snd)]
  apply Prod.ext
  · rw [mfderiv_fst]; rfl
  · apply Prod.ext
    · change mfderiv I₃ (𝓡 2) (Prod.snd ∘ Prod.snd) p v = _
      rw [mfderiv_comp_apply p mdifferentiableAt_snd mdifferentiableAt_snd,
        mfderiv_snd, mfderiv_snd]
      rfl
    · change mfderiv I₃ (𝓡 2) (Prod.fst ∘ Prod.snd) p v = _
      rw [mfderiv_comp_apply p mdifferentiableAt_fst mdifferentiableAt_snd,
        mfderiv_fst, mfderiv_snd]
      rfl

private theorem triple_area_components (p : TrineProduct) (v w : TangentSpace I₃ p) :
    (show ℝ from trineProductForm.eval₂ p v w) =
      (show ℝ from sphereAreaForm.eval₂ p.1 v.1 w.1) +
      ((show ℝ from sphereAreaForm.eval₂ p.2.1 v.2.1 w.2.1) +
       (show ℝ from sphereAreaForm.eval₂ p.2.2 v.2.2 w.2.2)) := by
  unfold trineProductForm
  rw [SmoothTwoForm.eval₂_prod, SmoothTwoForm.eval₂_prod]
  simp only [Manifold.tangentSpaceProdEquiv_apply]

/-- The factor permutation preserves the actual native product form. -/
theorem swapLast_area (p : TrineProduct) (v w : TangentSpace I₃ p) :
    (show ℝ from trineProductForm.eval₂ (swapLast p)
      (mfderiv I₃ I₃ swapLast p v) (mfderiv I₃ I₃ swapLast p w)) =
      (show ℝ from trineProductForm.eval₂ p v w) := by
  rw [triple_area_components, triple_area_components,
    swapLast_derivative, swapLast_derivative]
  change (sphereAreaForm.eval₂ p.1 v.1 w.1 : ℝ) +
      ((sphereAreaForm.eval₂ p.2.2 v.2.2 w.2.2 : ℝ) +
       (sphereAreaForm.eval₂ p.2.1 v.2.1 w.2.1 : ℝ)) = _
  exact congrArg (fun x : ℝ ↦ (sphereAreaForm.eval₂ p.1 v.1 w.1 : ℝ)+x) (add_comm _ _)

/-- The second-circle ambient map is the concrete factor swap after the first chart. -/
def otherAmbientMap : ambientDomain → TrineProduct := swapLast ∘ ambientMap

theorem contMDiff_otherAmbientMap : ContMDiff IS I₃ ∞ otherAmbientMap :=
  swapLast.contMDiff.comp contMDiff_ambientMap

/-- The second-circle chart has the same actual symplectic pullback. -/
theorem otherAmbientMap_area (z : ambientDomain) (v w : TangentSpace IS z) :
    (show ℝ from trineProductForm.eval₂ (otherAmbientMap z)
      (mfderiv IS I₃ otherAmbientMap z v) (mfderiv IS I₃ otherAmbientMap z w)) = area v w := by
  have hv := mfderiv_comp_apply z
    (swapLast.contMDiff.mdifferentiableAt (by simp))
    (contMDiff_ambientMap.mdifferentiableAt (by simp)) v
  have hw := mfderiv_comp_apply z
    (swapLast.contMDiff.mdifferentiableAt (by simp))
    (contMDiff_ambientMap.mdifferentiableAt (by simp)) w
  have he := congrArg₂ (fun u u' : TangentSpace I₃ (otherAmbientMap z) ↦
    (show ℝ from trineProductForm.eval₂ (otherAmbientMap z) u u')) hv hw
  exact he.trans ((swapLast_area (ambientMap z) _ _).trans (ambientMap_area z v w))

theorem otherAmbientMap_localDiffeomorph : IsLocalDiffeomorph IS I₃ ∞ otherAmbientMap :=
  fun z ↦ IsLocalDiffeomorphAt.comp I₃ TrineProduct (ambientMap_localDiffeomorph z)
    (swapLast.isLocalDiffeomorph (ambientMap z))

/-- Actual smooth inverse chart on the second clean circle, with the same branch source. -/
def otherBranchChart (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    PartialDiffeomorph IS I₃ ambientDomain TrineProduct ∞ :=
  (otherAmbientMap_localDiffeomorph.isLocalDiffeomorphOn (branchSet lo hi)).partialDiffeomorphOfInjOn
    (isOpen_branchSet lo hi) (fun _ hz _ hw h ↦
      ambientMap_injOn_branchSet lo hi hlen hz hw (swapLast.injective h))

@[simp] theorem otherBranchChart_source (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    (otherBranchChart lo hi hlen).source = branchSet lo hi := by
  simp only [otherBranchChart, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]

@[simp] theorem otherBranchChart_target (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    (otherBranchChart lo hi hlen).target = otherAmbientMap '' branchSet lo hi := by
  simp only [otherBranchChart, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target]

@[simp] theorem otherBranchChart_apply (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) (z : ambientDomain) :
    otherBranchChart lo hi hlen z = otherAmbientMap z := by
  simp only [otherBranchChart, IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn]

/-- Swapping two factors preserves the actual native trine constraint. -/
theorem swapLast_trineMoment (p : TrineProduct) : trineMoment (swapLast p) = trineMoment p := by
  simp [trineMoment, add_comm]

/-- The second chart attaches its lower real boundary to the actual trine. -/
theorem otherAmbientMap_real_boundary_trine (z : ambientDomain)
    (hp : z.val.1.2=0) (hb : z.val.2.1.2=0) (hd : z.val.2.2.2=0) :
    trineMoment (otherAmbientMap z) = 0 := by
  rw [otherAmbientMap, Function.comp_apply, swapLast_trineMoment]
  exact ambientMap_real_boundary_trine z hp hb hd

/-- The second chart has the same exact upper equator boundary. -/
theorem otherAmbientMap_equators_iff (z : ambientDomain) :
    (((otherAmbientMap z).1 : Vec3) 2=0 ∧ ((otherAmbientMap z).2.1 : Vec3) 2=0 ∧
      ((otherAmbientMap z).2.2 : Vec3) 2=0) ↔
    z.val.1.2=0 ∧ z.val.2.1.1=0 ∧ z.val.2.2.1=0 := by
  rw [and_comm (a := (((otherAmbientMap z).2.1 : Vec3) 2=0))
    (b := (((otherAmbientMap z).2.2 : Vec3) 2=0))]
  exact ambientMap_equators_iff z

/-- The first chart's common circle is the ordered `q,q+2π/3,q−2π/3` trine. -/
theorem coordinates_axisPoint (q : ℝ) :
    coordinates (axisPoint q) = ((q,0),((q+2*Real.pi/3,0),(q-2*Real.pi/3,0))) := by
  obtain ⟨hx,hy⟩ := TrineAngles.angles_at_origin
  simp [coordinates_apply, axisPoint, hx, hy]

theorem ambientMap_axisPoint_coe (q : ℝ) :
    (((ambientMap (axisPoint q)).1 : Vec3),
      (((ambientMap (axisPoint q)).2.1 : Vec3), ((ambientMap (axisPoint q)).2.2 : Vec3))) =
    (SphereCylinder.angleVector (q,0),
      (SphereCylinder.angleVector (q+2*Real.pi/3,0),
       SphereCylinder.angleVector (q-2*Real.pi/3,0))) := by
  change (SphereCylinder.angleVector ((coordinates (axisPoint q)).1),
      (SphereCylinder.angleVector ((coordinates (axisPoint q)).2.1),
       SphereCylinder.angleVector ((coordinates (axisPoint q)).2.2))) = _
  rw [coordinates_axisPoint]

/-- The second chart's common circle is the other ordered equilateral trine. -/
theorem otherAmbientMap_axisPoint_coe (q : ℝ) :
    (((otherAmbientMap (axisPoint q)).1 : Vec3),
      (((otherAmbientMap (axisPoint q)).2.1 : Vec3), ((otherAmbientMap (axisPoint q)).2.2 : Vec3))) =
    (SphereCylinder.angleVector (q,0),
      (SphereCylinder.angleVector (q-2*Real.pi/3,0),
       SphereCylinder.angleVector (q+2*Real.pi/3,0))) :=
  congrArg (fun p : Vec3 × (Vec3 × Vec3) ↦ (p.1,(p.2.2,p.2.1))) (ambientMap_axisPoint_coe q)

/-- Positive-arc chart on the second clean circle. -/
def otherPositiveChart : PartialDiffeomorph IS I₃ ambientDomain TrineProduct ∞ :=
  otherBranchChart (-Real.pi/4) (5*Real.pi/4) (by linarith [Real.pi_pos])

/-- Negative-arc chart on the second clean circle. -/
def otherNegativeChart : PartialDiffeomorph IS I₃ ambientDomain TrineProduct ∞ :=
  otherBranchChart (-5*Real.pi/4) (Real.pi/4) (by linarith [Real.pi_pos])

open Floer Simplification15.BalancedNative

/-- The positive compactified ambient arc on the second clean circle. -/
def otherPositiveAmbientArc (ε : ℝ) (hε : 0<ε) : C(ChordInterval × ChordInterval,TrineProduct) :=
  ⟨fun z ↦ swapLast (positiveAmbientArc ε hε z),
    swapLast.continuous.comp (positiveAmbientArc ε hε).continuous⟩

/-- The negative compactified ambient arc on the second clean circle. -/
def otherNegativeAmbientArc (ε : ℝ) (hε : 0<ε) : C(ChordInterval × ChordInterval,TrineProduct) :=
  ⟨fun z ↦ swapLast (negativeAmbientArc ε hε z),
    swapLast.continuous.comp (negativeAmbientArc ε hε).continuous⟩

theorem otherPositiveDomainArc_in_chart (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) : positiveDomainArc ε hε z ∈ otherPositiveChart.source :=
  positiveDomainArc_in_chart ε hε z

theorem otherNegativeDomainArc_in_chart (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) : negativeDomainArc ε hε z ∈ otherNegativeChart.source :=
  negativeDomainArc_in_chart ε hε z

/-- Both constructed arcs have common ends after the actual symplectic permutation. -/
theorem otherAmbientArcs_same_ends (ε : ℝ) (hε : 0<ε) (t : ChordInterval) :
    otherPositiveAmbientArc ε hε (chordStart,t) = otherNegativeAmbientArc ε hε (chordStart,t) ∧
    otherPositiveAmbientArc ε hε (chordFinish,t) = otherNegativeAmbientArc ε hε (chordFinish,t) :=
  ⟨congrArg swapLast (ambientArcs_same_ends ε hε t).1,
    congrArg swapLast (ambientArcs_same_ends ε hε t).2⟩

/-- Swapping preserves the actual trine and all three equator equations. -/
theorem swapLast_boundaries (p : TrineProduct)
    (hp : trineMoment p=0 ∧ ((p.1:Vec3) 2=0 ∧ (p.2.1:Vec3) 2=0 ∧ (p.2.2:Vec3) 2=0)) :
    trineMoment (swapLast p)=0 ∧
      (((swapLast p).1:Vec3) 2=0 ∧ ((swapLast p).2.1:Vec3) 2=0 ∧ ((swapLast p).2.2:Vec3) 2=0) :=
  ⟨(swapLast_trineMoment p).trans hp.1, hp.2.1, hp.2.2.2, hp.2.2.1⟩

theorem otherPositiveAmbientArc_boundaries (ε : ℝ) (hε : 0<ε) (z : ChordInterval × ChordInterval) :
    trineMoment (otherPositiveAmbientArc ε hε z)=0 ∧
      (((otherPositiveAmbientArc ε hε z).1:Vec3) 2=0 ∧
        ((otherPositiveAmbientArc ε hε z).2.1:Vec3) 2=0 ∧
        ((otherPositiveAmbientArc ε hε z).2.2:Vec3) 2=0) :=
  swapLast_boundaries _ (positiveAmbientArc_boundaries ε hε z)

theorem otherNegativeAmbientArc_boundaries (ε : ℝ) (hε : 0<ε) (z : ChordInterval × ChordInterval) :
    trineMoment (otherNegativeAmbientArc ε hε z)=0 ∧
      (((otherNegativeAmbientArc ε hε z).1:Vec3) 2=0 ∧
        ((otherNegativeAmbientArc ε hε z).2.1:Vec3) 2=0 ∧
        ((otherNegativeAmbientArc ε hε z).2.2:Vec3) 2=0) :=
  swapLast_boundaries _ (negativeAmbientArc_boundaries ε hε z)

/-- The factor swap preserves native smoothness of the entire finite positive strip. -/
theorem otherPositiveAmbientArc_smooth (ε : ℝ) (hε : 0<ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ ∞ (stripMap (otherPositiveAmbientArc ε hε)) closedStrip :=
  swapLast.contMDiff.comp_contMDiffOn (positiveAmbientArc_smooth ε hε)

/-- The finite negative strip on the second circle is smooth as well. -/
theorem otherNegativeAmbientArc_smooth (ε : ℝ) (hε : 0<ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ ∞ (stripMap (otherNegativeAmbientArc ε hε)) closedStrip :=
  swapLast.contMDiff.comp_contMDiffOn (negativeAmbientArc_smooth ε hε)

/-- The actual second-circle maps retain distinct input and output endpoints. -/
theorem otherPositiveAmbientArc_distinct_ends (ε : ℝ) (hε : 0<ε) (t : ChordInterval) :
    otherPositiveAmbientArc ε hε (chordFinish,t) ≠ otherPositiveAmbientArc ε hε (chordStart,t) :=
  fun h ↦ positiveAmbientArc_distinct_ends ε hε t (swapLast.injective h)

end JainFirst.Pairwise.TrineAmbient
