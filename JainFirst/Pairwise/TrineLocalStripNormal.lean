module

public import JainFirst.Pairwise.TrineLocalChordNormal
public import JainFirst.Pairwise.NativeOrthogonalBoundary

/-! All normal coordinates of a model-contained native strip vanish.
The proof applies the holomorphic-square argument to the two actual normal
projections, after deriving their equations and end values from the strip. -/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace TauCeti Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativePlanarBarrier NativePlanarProjection
set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => ChordInterval × ChordInterval

/-- Either of the two complex normal coordinate projections. -/
def normalProjection (second : Bool) : Space →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((if second then ContinuousLinearMap.snd ℝ Plane Plane
      else ContinuousLinearMap.fst ℝ Plane Plane).comp
        (ContinuousLinearMap.snd ℝ Plane (Plane × Plane)))

@[simp] theorem normalProjection_false (z : Space) :
    normalProjection false z=⟨z.2.1.1,z.2.1.2⟩ := rfl

@[simp] theorem normalProjection_true (z : Space) :
    normalProjection true z=⟨z.2.2.1,z.2.2.2⟩ := rfl

/-- The normal projections intertwine the standard structures. -/
theorem normalProjection_J (second : Bool) (z : Space) :
    normalProjection second (fullLinearJ z)=Complex.I * normalProjection second z := by
  cases second <;> apply Complex.ext <;> simp [fullLinearJ_apply,Complex.mul_re,Complex.mul_im]

/-- The balanced Hamiltonian has no normal component. -/
theorem normalProjection_balancedVector (second : Bool) (ε : ℝ) (z : Space) :
    normalProjection second (balancedVector ε z)=0 := by
  cases second <;> rfl

/-- The actual continuous normal projection of a compactified coordinate lift. -/
def normalLift (second : Bool) (v : C(Square,ambientDomain)) : C(Square,ℂ) :=
  ⟨fun p ↦ normalProjection second (v p).val,
    (normalProjection second).continuous.comp (continuous_subtype_val.comp v.continuous)⟩

/-- Native Floer solutions have holomorphic normal coordinate functions. -/
theorem nativeLift_normal_analyticAt
    {D : StripData trineProductForm} (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (other : Bool) (v : C(Square,ambientDomain))
    (hv : ∀ a, circleMap other (v a)=u.map a)
    (hs : ContMDiffOn IP IS ∞ (stripMap v) closedStrip)
    (hU : ∀ a, ambientMap (v a) ∈ localModelTube)
    (hJ : ∀ z ∈ openStrip, ∀ w : TangentSpace I₃ (stripMap u.map z),
      D.complexStructure.tangentEndomorphism (z.2,stripMap u.map z) w =
        globalStructure (stripMap u.map z) w)
    (second : Bool) {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℂ (complexStripMap (normalLift second v)) z := by
  have ho : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  have hdiff (w : ℂ) (hw : w.im ∈ Ioo (0 : ℝ) 1) :
      DifferentiableAt ℂ (complexStripMap (normalLift second v)) w := by
    have hw' : (w.re,w.im) ∈ openStrip := hw
    have hd := (((liftCoordinates_smooth v hs).mono
      (show openStrip ⊆ closedStrip from fun _ h ↦ Ioo_subset_Icc_self h)).differentiableOn
      (by simp)).differentiableAt (ho.mem_nhds hw')
    have hc := (normalProjection second).hasFDerivAt.comp (w.re,w.im) hd.hasFDerivAt
    change DifferentiableAt ℂ
      (fun z : ℂ ↦ normalProjection second (liftCoordinates v (z.re,z.im))) w
    apply differentiableAt_complex_of_real_CR hc.differentiableAt
    have he := congrArg (normalProjection second)
      (nativeLift_balanced_equation ε hH u other v hv hs hU hJ hw')
    rw [map_add,map_zero,normalProjection_J,map_sub,normalProjection_balancedVector,sub_zero] at he
    rw [hc.fderiv]
    exact he
  have hall : DifferentiableOn ℂ (complexStripMap (normalLift second v))
      (Complex.im ⁻¹' Ioo (0 : ℝ) 1) :=
    fun w hw ↦ (hdiff w hw).differentiableWithinAt
  exact hall.analyticAt ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz)

/-- The entire compactified lift of every actual model strip has zero normal
coordinates. No mixed-boundary second-order equation or decay rate is needed. -/
theorem nativeLift_normal_zero
    {D : StripData trineProductForm} (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (other : Bool) (v : C(Square,ambientDomain))
    (hv : ∀ a, circleMap other (v a)=u.map a)
    (hs : ContMDiffOn IP IS ∞ (stripMap v) closedStrip)
    (hU : ∀ a, ambientMap (v a) ∈ localModelTube)
    (hpair : ∀ a, v a ∈ pairDomain)
    (hJ : ∀ z ∈ openStrip, ∀ w : TangentSpace I₃ (stripMap u.map z),
      D.complexStructure.tangentEndomorphism (z.2,stripMap u.map z) w =
        globalStructure (stripMap u.map z) w) :
    ∀ p, (v p).val.2=((0,0),(0,0)) := by
  let v₀ : C(ChordInterval,ambientDomain) :=
    ⟨fun b ↦ v (chordStart,b),v.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let v₁ : C(ChordInterval,ambientDomain) :=
    ⟨fun b ↦ v (chordFinish,b),v.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h₀ : ∀ b, (v (chordStart,b)).val.2=((0,0),(0,0)) :=
    nativeChord_lift_normal_zero ε hH y other v₀
      (fun b ↦ (hv _).trans (u.atOutput b)) (fun b ↦ hU _) (fun b ↦ hpair _)
  have h₁ : ∀ b, (v (chordFinish,b)).val.2=((0,0),(0,0)) :=
    nativeChord_lift_normal_zero ε hH x other v₁
      (fun b ↦ (hv _).trans (u.atInput b)) (fun b ↦ hU _) (fun b ↦ hpair _)
  have hbot (a : ChordInterval) := (circleMap_trine_iff other (v (a,chordStart))
    (hpair _)).mp (by rw [hv]; exact u.atLower a)
  have htop (a : ChordInterval) := (circleMap_equators_iff other (v (a,chordFinish))).mp
    (by rw [hv]; exact u.atUpper a)
  have hn (second : Bool) : ∀ p, normalLift second v p=0 := by
    apply compactified_zero_of_orthogonal_boundary (normalLift second v)
    · intro b
      change normalProjection second (v (chordStart,b)).val=0
      cases second
      · rw [normalProjection_false,h₀]; rfl
      · rw [normalProjection_true,h₀]; rfl
    · intro b
      change normalProjection second (v (chordFinish,b)).val=0
      cases second
      · rw [normalProjection_false,h₁]; rfl
      · rw [normalProjection_true,h₁]; rfl
    · intro a
      cases second
      · exact (hbot a).2.1
      · exact (hbot a).2.2
    · intro a
      cases second
      · exact (htop a).2.1
      · exact (htop a).2.2
    · exact fun z hz ↦ nativeLift_normal_analyticAt ε hH u other v hv hs hU hJ second hz
  intro p
  have hf := hn false p
  have ht := hn true p
  change (⟨(v p).val.2.1.1,(v p).val.2.1.2⟩ : ℂ)=0 at hf
  change (⟨(v p).val.2.2.1,(v p).val.2.2.2⟩ : ℂ)=0 at ht
  exact Prod.ext (Prod.ext (congrArg Complex.re hf) (congrArg Complex.im hf))
    (Prod.ext (congrArg Complex.re ht) (congrArg Complex.im ht))

end JainFirst.Pairwise.TrineAmbient
