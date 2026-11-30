module

public import JainFirst.NativeInterface.PolygonBoundaryGraphChange
public import JainFirst.NativeInterface.PolygonLocalFibreInverse

/-! Pull a genuine finite-feature fibre inverse back to a half-plane
neighborhood. The feature map only needs smoothness up to the actual side. -/

public noncomputable section

open Complex Function Set TauCeti TopologicalSpace
open scoped ContDiff

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "Half" Ω:max => Set.inter (Ω : Set ℂ) (Set.preimage Complex.im (Ici (0 : ℝ)))
local notation "EdgePart" U:max => Set.inter U (Set.preimage (Complex.im ∘ Prod.fst) (Ici (0 : ℝ)))

theorem exists_polygonBoundaryFeatureNeighborhood
    {Ω : Opens ℂ} {r : ℝ} (hr : (r : ℂ) ∈ Ω)
    {χ : ℂ → A} (hχ : ContDiffOn ℝ ∞ χ (Half Ω))
    {g₀ : A × E → F} {O : Set (A × E)} (hO : IsOpen O) (hg₀ : ContDiffOn ℝ ∞ g₀ O)
    (e : OpenPartialHomeomorph (A × E) (A × F))
    (he : ∀ q, e q = (q.1,g₀ q)) (heSmooth : ContDiffOn ℝ ∞ e.symm e.target)
    {u : ℂ → E} (hu : ContinuousOn u (Half Ω))
    {W₀ : Set (ℂ × E)} {U₀ : Set (ℂ × F)} (hW₀ : IsOpen W₀) (hU₀ : IsOpen U₀)
    (hrE : (χ r,u r) ∈ e.source) (hrO : (χ r,u r) ∈ O)
    (hrW : ((r : ℂ),u r) ∈ W₀) (hrU : ((r : ℂ),g₀ (χ r,u r)) ∈ U₀) :
    let g (w : ℂ × E) := g₀ (χ w.1,w.2)
    let k (w : ℂ × F) := (e.symm (χ w.1,w.2)).2
    ∃ Ω' : Opens ℂ, (r : ℂ) ∈ Ω' ∧ (Ω' : Set ℂ) ⊆ Ω ∧
      ∃ W : Set (ℂ × E), ∃ U : Set (ℂ × F),
        IsOpen W ∧ IsOpen U ∧ W ⊆ W₀ ∧ U ⊆ U₀ ∧
        ContDiffOn ℝ ∞ g (EdgePart W) ∧ ContDiffOn ℝ ∞ k (EdgePart U) ∧
        MapsTo (fun w : ℂ × E ↦ (χ w.1,w.2)) (EdgePart W) O ∧
        MapsTo (fun w : ℂ × F ↦ (w.1,k w)) (EdgePart U) (EdgePart W) ∧
        ∀ z ∈ Half Ω', (z,u z) ∈ W ∧ (z,g (z,u z)) ∈ U ∧ k (z,g (z,u z)) = u z := by
  let H : Set ℂ := Half Ω
  let DE := H ×ˢ (univ : Set E)
  let DF := H ×ˢ (univ : Set F)
  let p (q : ℂ × E) := (χ q.1,q.2)
  let t (q : ℂ × F) := (χ q.1,q.2)
  let g := g₀ ∘ p
  let k (q : ℂ × F) := (e.symm (t q)).2
  let s (q : ℂ × F) := (q.1,k q)
  have hrH : (r : ℂ) ∈ H := ⟨hr,by simp⟩
  have hp0 : MapsTo (Prod.fst : ℂ × E → ℂ) DE H := fun _ h ↦ h.1
  have ht0 : MapsTo (Prod.fst : ℂ × F → ℂ) DF H := fun _ h ↦ h.1
  have hp : ContDiffOn ℝ ∞ p DE := (hχ.comp contDiffOn_fst hp0).prodMk contDiffOn_snd
  have ht : ContDiffOn ℝ ∞ t DF := (hχ.comp contDiffOn_fst ht0).prodMk contDiffOn_snd
  obtain ⟨W₁,hW₁,heW⟩ := continuousOn_iff'.mp hp.continuousOn (e.source ∩ O) (e.open_source.inter hO)
  obtain ⟨U₁,hU₁,heU⟩ := continuousOn_iff'.mp ht.continuousOn e.target e.open_target
  let W := W₁ ∩ (Ω ×ˢ (univ : Set E)) ∩ W₀
  let U₂ := U₁ ∩ (Ω ×ˢ (univ : Set F)) ∩ U₀
  have hW : IsOpen W := (hW₁.inter (Ω.isOpen.prod isOpen_univ)).inter hW₀
  have hU₂ : IsOpen U₂ := (hU₁.inter (Ω.isOpen.prod isOpen_univ)).inter hU₀
  have hEW : MapsTo p (EdgePart W) (e.source ∩ O) := by
    intro q hq
    have hqD : q ∈ DE := ⟨⟨hq.1.1.2.1,hq.2⟩,mem_univ _⟩
    have hq₁ : q ∈ W₁ ∩ DE := ⟨hq.1.1.1,hqD⟩
    rw [← heW] at hq₁
    exact hq₁.1
  have hFU : MapsTo t (EdgePart U₂) e.target := by
    intro q hq
    have hqD : q ∈ DF := ⟨⟨hq.1.1.2.1,hq.2⟩,mem_univ _⟩
    have hq₁ : q ∈ U₁ ∩ DF := ⟨hq.1.1.1,hqD⟩
    rw [← heU] at hq₁
    exact hq₁.1
  have hg : ContDiffOn ℝ ∞ g (EdgePart W) :=
    hg₀.comp (hp.mono (fun q hq ↦ ⟨⟨hq.1.1.2.1,hq.2⟩,mem_univ _⟩)) (fun _ h ↦ (hEW h).2)
  have hk₂ : ContDiffOn ℝ ∞ k (EdgePart U₂) :=
    contDiffOn_snd.comp (heSmooth.comp (ht.mono (fun q hq ↦ ⟨⟨hq.1.1.2.1,hq.2⟩,mem_univ _⟩)) hFU)
      (mapsTo_univ _ _)
  have hs₂ : ContDiffOn ℝ ∞ s (EdgePart U₂) := contDiffOn_fst.prodMk hk₂
  obtain ⟨U₃,hU₃,heU₃⟩ := continuousOn_iff'.mp hs₂.continuousOn W hW
  let U := U₃ ∩ U₂
  have hU : IsOpen U := hU₃.inter hU₂
  have hSub : EdgePart U ⊆ EdgePart U₂ := fun _ h ↦ ⟨h.1.2,h.2⟩
  have hBack : MapsTo s (EdgePart U) (EdgePart W) := by
    intro q hq
    have hq₃ : q ∈ U₃ ∩ EdgePart U₂ := ⟨hq.1.1,hSub hq⟩
    rw [← heU₃] at hq₃
    exact ⟨hq₃.1,hq.2⟩
  have hrW₁ : ((r : ℂ),u r) ∈ W := by
    have hh : ((r : ℂ),u r) ∈ p ⁻¹' (e.source ∩ O) ∩ DE := ⟨⟨hrE,hrO⟩,hrH,mem_univ _⟩
    rw [heW] at hh
    exact ⟨⟨hh.1,hr,mem_univ _⟩,hrW⟩
  have hrInv : k (r,g (r,u r)) = u r := by
    have hh := congrArg Prod.snd (e.left_inv hrE)
    rwa [he] at hh
  have hrU₂ : ((r : ℂ),g (r,u r)) ∈ EdgePart U₂ := by
    have hh := e.map_source hrE
    rw [he] at hh
    have hq : ((r : ℂ),g (r,u r)) ∈ t ⁻¹' e.target ∩ DF := ⟨hh,hrH,mem_univ _⟩
    rw [heU] at hq
    exact ⟨⟨⟨hq.1,hr,mem_univ _⟩,hrU⟩,hrH.2⟩
  have hrU' : ((r : ℂ),g (r,u r)) ∈ U := by
    have hq : ((r : ℂ),g (r,u r)) ∈ s ⁻¹' W ∩ EdgePart U₂ := ⟨by
      change ((r : ℂ),k (r,g (r,u r))) ∈ W
      rwa [hrInv], hrU₂⟩
    rw [heU₃] at hq
    exact ⟨hq.1,hrU₂.1⟩
  let a (z : ℂ) := (z,u z)
  have ha : ContinuousOn a H := continuousOn_id.prodMk hu
  obtain ⟨V₁,hV₁,heV₁⟩ := continuousOn_iff'.mp ha W hW
  let H' := V₁ ∩ H
  have hrV₁ : (r : ℂ) ∈ V₁ := by
    have h : (r : ℂ) ∈ a ⁻¹' W ∩ H := ⟨hrW₁,hrH⟩
    rw [heV₁] at h
    exact h.1
  have ha' : MapsTo a H' (EdgePart W) := by
    intro q hq
    have hq' : q ∈ a ⁻¹' W ∩ H := heV₁.symm ▸ hq
    exact ⟨hq'.1,hq.2.2⟩
  have hb : ContinuousOn (fun z ↦ (z,g (a z))) H' :=
    continuousOn_id.prodMk (hg.continuousOn.comp (ha.mono inter_subset_right) ha')
  obtain ⟨V₂,hV₂,heV₂⟩ := continuousOn_iff'.mp hb U hU
  have hrV₂ : (r : ℂ) ∈ V₂ := by
    have h : (r : ℂ) ∈ (fun z ↦ (z,g (a z))) ⁻¹' U ∩ H' := ⟨hrU',hrV₁,hrH⟩
    rw [heV₂] at h
    exact h.1
  let Ω' : Opens ℂ := ⟨(Ω : Set ℂ) ∩ V₁ ∩ V₂, (Ω.isOpen.inter hV₁).inter hV₂⟩
  refine ⟨Ω',⟨⟨hr,hrV₁⟩,hrV₂⟩,fun _ h ↦ h.1.1,W,U,hW,hU,inter_subset_right,
    fun _ h ↦ h.2.2,hg,hk₂.mono hSub,fun _ h ↦ (hEW h).2,hBack,?_⟩
  intro z hz
  have hzh : z ∈ H' := ⟨hz.1.1.2,hz.1.1.1,hz.2⟩
  have hzU : (z,g (z,u z)) ∈ U := by
    have h : z ∈ V₂ ∩ H' := ⟨hz.1.2,hzh⟩
    rw [← heV₂] at h
    exact h.1
  have hze := ha' hzh
  refine ⟨hze.1,hzU,?_⟩
  have hleft := congrArg Prod.snd (e.left_inv (hEW hze).1)
  rw [he] at hleft
  exact hleft

end JainFirst.NativeInterface
