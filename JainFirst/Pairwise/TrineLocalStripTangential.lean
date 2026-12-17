module

public import JainFirst.Pairwise.TrineLocalStripNormal
public import JainFirst.Pairwise.TrineLocalChordTangential
public import JainFirst.Pairwise.BalancedStripDifferentiation

/-! The actual cotangent coordinate vanishes. Native chord equations give
the zero end values, compactified continuity gives uniform decay, and the
ordinary differentiated strip equation supplies the DD reaction barrier. -/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace TauCeti Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer
set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => ChordInterval × ChordInterval

/-- Compactified continuity and zero end paths give exactly the uniform
two-ended scalar decay used by the DD barrier. -/
theorem compactified_real_zero_ends_uniform_tail (b : C(Square,ℝ))
    (hstart : ∀ t, b (chordStart,t)=0) (hfinish : ∀ t, b (chordFinish,t)=0) :
    ∀ η > 0, ∃ R : ℝ, ∀ s t : ℝ,
      R ≤ |s| → t ∈ Icc 0 1 → |stripMap b (s,t)| ≤ η := by
  intro η hη
  obtain ⟨R₁,hR₁⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atTop b) η hη)
  obtain ⟨R₀,hR₀⟩ := eventually_atBot.1
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atBot b) η hη)
  refine ⟨max R₁ (-R₀),?_⟩
  intro s t hs _ht
  rcases le_or_gt 0 s with hp|hn
  · have hh := hR₁ s (by simpa only [abs_of_nonneg hp] using
      (le_max_left R₁ (-R₀)).trans hs) (chordParameter t)
    rw [hfinish] at hh
    exact (by simpa only [stripMap,Real.dist_eq,zero_sub,abs_neg] using hh : |stripMap b (s,t)|<η).le
  · have hss : s ≤ R₀ := by
      have hh := (le_max_right R₁ (-R₀)).trans hs
      rw [abs_of_neg hn] at hh
      linarith
    have hh := hR₀ s hss (chordParameter t)
    rw [hstart] at hh
    exact (by simpa only [stripMap,Real.dist_eq,zero_sub,abs_neg] using hh : |stripMap b (s,t)|<η).le

/-- Both asymptotic paths of an actual lifted strip have zero cotangent
coordinate at small scale, by the native chord equation. -/
theorem nativeLift_cotangent_ends_zero
    {D : StripData trineProductForm} (ε : ℝ) (hε : ε^2 ≤ 1)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (other : Bool) (v : C(Square,ambientDomain))
    (hv : ∀ a, circleMap other (v a)=u.map a)
    (hU : ∀ a, ambientMap (v a) ∈ localModelTube)
    (hpair : ∀ a, v a ∈ pairDomain) :
    (∀ t, (v (chordStart,t)).val.1.2=0) ∧
      (∀ t, (v (chordFinish,t)).val.1.2=0) := by
  let v₀ : C(ChordInterval,ambientDomain) :=
    ⟨fun t ↦ v (chordStart,t),v.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let v₁ : C(ChordInterval,ambientDomain) :=
    ⟨fun t ↦ v (chordFinish,t),v.continuous.comp (continuous_const.prodMk continuous_id)⟩
  exact ⟨nativeChord_lift_cotangent_zero ε hε hH y other v₀
    (fun t ↦ (hv _).trans (u.atOutput t)) (fun t ↦ hU _) (fun t ↦ hpair _),
    nativeChord_lift_cotangent_zero ε hε hH x other v₁
    (fun t ↦ (hv _).trans (u.atInput t)) (fun t ↦ hU _) (fun t ↦ hpair _)⟩

/-- The cotangent coordinate of every actual model strip is identically
zero. All regularity, end decay and second-order equations needed by the
scalar barrier are proved from the native strip and its constructed lift. -/
theorem nativeLift_cotangent_zero
    {D : StripData trineProductForm} (ε : ℝ) (hε : ε^2 ≤ 1)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (other : Bool) (v : C(Square,ambientDomain))
    (hv : ∀ a, circleMap other (v a)=u.map a)
    (hs : ContMDiffOn IP IS ∞ (stripMap v) Floer.closedStrip)
    (hU : ∀ a, ambientMap (v a) ∈ localModelTube)
    (hpair : ∀ a, v a ∈ pairDomain)
    (hJ : ∀ z ∈ openStrip, ∀ w : TangentSpace I₃ (stripMap u.map z),
      D.complexStructure.tangentEndomorphism (z.2,stripMap u.map z) w =
        globalStructure (stripMap u.map z) w) :
    ∀ a, (v a).val.1.2=0 := by
  let q : ℝ × ℝ → ℝ := fun z ↦ (liftCoordinates v z).1.1
  let p : ℝ × ℝ → ℝ := fun z ↦ (liftCoordinates v z).1.2
  let b : C(Square,ℝ) :=
    ⟨fun a ↦ (v a).val.1.2,((continuous_subtype_val.comp v.continuous).fst).snd⟩
  have ho : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  have hsf := liftCoordinates_smooth v hs
  have h2 (z : ℝ × ℝ) (hz : z ∈ openStrip) : ContDiffAt ℝ 2 (liftCoordinates v) z :=
    ((hsf.mono (show openStrip ⊆ Floer.closedStrip from fun _ h ↦ Ioo_subset_Icc_self h)).contDiffAt
      (ho.mem_nhds hz)).of_le (by simp)
  have he (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      fderiv ℝ q z (1,0)-fderiv ℝ p z (0,1)=ε*Real.sin (q z)*Real.cos (p z) ∧
      fderiv ℝ p z (1,0)+fderiv ℝ q z (0,1)=ε*Real.cos (q z)*Real.sin (p z) := by
    have hd := ((h2 z hz).differentiableAt (by norm_num)).hasFDerivAt
    have hqf : fderiv ℝ q z = _ := hd.fst.fst.fderiv
    have hpf : fderiv ℝ p z = _ := hd.fst.snd.fderiv
    rw [hqf,hpf]
    have h := (balanced_residual_iff ε (liftCoordinates v z) _ _).mp
      (nativeLift_balanced_equation ε hH u other v hv hs hU hJ hz)
    exact ⟨h.1,h.2.1⟩
  have hop (z : ℝ × ℝ) (hz : z ∈ openStrip) :=
    JainFirst.Simplification12.balanced_second_order_equation ε
      (show ContDiffAt ℝ 2 q z from (h2 z hz).fst.fst)
      (show ContDiffAt ℝ 2 p z from (h2 z hz).fst.snd)
      (Filter.eventually_of_mem (ho.mem_nhds hz) (fun w hw ↦ he w hw))
  have hbot (s : ChordInterval) := ((circleMap_trine_iff other _ (hpair (s,chordStart))).mp
    (by rw [hv]; exact u.atLower s)).1
  have htop (s : ChordInterval) := ((circleMap_equators_iff other (v (s,chordFinish))).mp
    (by rw [hv]; exact u.atUpper s)).1
  obtain ⟨hstart,hfinish⟩ := nativeLift_cotangent_ends_zero ε hε hH u other v hv hU hpair
  have htail := compactified_real_zero_ends_uniform_tail b hstart hfinish
  have hpzero := JainFirst.Simplification12.balanced_strip_zero_DD
    (b := p) (c := fun z ↦ -2*ε*Real.cos (q z)*Real.cos (p z))
    (hsf.fst.snd.continuousOn.mono (fun _ hz ↦ hz.2))
    (fun z hz0 hz1 ↦ (h2 z ⟨hz0,hz1⟩).fst.snd)
    (fun s ↦ by simpa [p,liftCoordinates,stripMap,chordParameter] using hbot (stripParameter s))
    (fun s ↦ by simpa [p,liftCoordinates,stripMap,chordParameter] using htop (stripParameter s))
    htail (sq_nonneg ε) hε
    (fun z hz0 hz1 ↦ by simpa only [neg_mul,sub_eq_add_neg] using hop z ⟨hz0,hz1⟩)
  let bc : C(Square,ℂ) :=
    ⟨fun a ↦ (b a : ℂ),Complex.continuous_ofReal.comp b.continuous⟩
  have hall := NativePlanarRigidity.compactified_eq_of_stripMap_eq bc (c := 0) (by
    intro z hz
    change (p (z.re,z.im) : ℂ)=0
    rw [hpzero (z.re,z.im) ⟨mem_univ _,hz⟩]
    rfl)
  intro a
  exact congrArg Complex.re (hall a)

/-- After the proved cotangent vanishing, the actual native equations are
q_t=0 and q_s=ε sin q. -/
theorem nativeLift_sine_equations
    {D : StripData trineProductForm} (ε : ℝ) (hε : ε^2 ≤ 1)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (other : Bool) (v : C(Square,ambientDomain))
    (hv : ∀ a, circleMap other (v a)=u.map a)
    (hs : ContMDiffOn IP IS ∞ (stripMap v) Floer.closedStrip)
    (hU : ∀ a, ambientMap (v a) ∈ localModelTube)
    (hpair : ∀ a, v a ∈ pairDomain)
    (hJ : ∀ z ∈ openStrip, ∀ w : TangentSpace I₃ (stripMap u.map z),
      D.complexStructure.tangentEndomorphism (z.2,stripMap u.map z) w =
        globalStructure (stripMap u.map z) w)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    (fderiv ℝ (liftCoordinates v) z (0,1)).1.1=0 ∧
      (fderiv ℝ (liftCoordinates v) z (1,0)).1.1=ε*Real.sin (liftCoordinates v z).1.1 := by
  have hp := nativeLift_cotangent_zero ε hε hH u other v hv hs hU hpair hJ
  have hpf : (fun z ↦ (liftCoordinates v z).1.2) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ hp _
  have ho : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  have hd := (((liftCoordinates_smooth v hs).mono
    (show openStrip ⊆ Floer.closedStrip from fun _ h ↦ Ioo_subset_Icc_self h)).differentiableOn
      (by simp)).differentiableAt (ho.mem_nhds hz)
  have hder := hd.hasFDerivAt.fst.snd.fderiv
  rw [hpf] at hder
  have hzder : fderiv ℝ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) z=0 := (hasFDerivAt_const (0 : ℝ) z).fderiv
  rw [hzder] at hder
  have hder0 (w : ℝ × ℝ) : (fderiv ℝ (liftCoordinates v) z w).1.2=0 :=
    (congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L w) hder).symm
  have he := (balanced_residual_iff ε (liftCoordinates v z) _ _).mp
    (nativeLift_balanced_equation ε hH u other v hv hs hU hJ hz)
  have hpz : (liftCoordinates v z).1.2=0 := hp _
  rw [hder0,hder0,hpz,Real.sin_zero,Real.cos_zero,mul_zero,mul_one,zero_add,sub_zero] at he
  exact ⟨he.2.1,he.1⟩

end JainFirst.Pairwise.TrineAmbient
