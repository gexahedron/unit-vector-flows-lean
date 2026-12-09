module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentFilled
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidual

/-! On the actual first roots, the checked filled outer ray and the exact
interior or signed boundary neck produce attachment or original charge. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage
  StableExtraction StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

private theorem compact_root_neck_anchor
    {A : ℂ → R2} (hAc : Continuous A) {q : ℂ} {p : R2} (hAq : A q = p)
    {c : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 q)) (hρ : Tendsto ρ atTop (𝓝 0))
    {v : ℕ → X} {x : X} (hv : Tendsto v atTop (𝓝 x)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, dist (compactNeckEuclideanReadback (A (c n + (ρ n : ℂ)),v n))
      (compactNeckEuclideanReadback (p,x)) < η := by
  have hρc : Tendsto (fun n ↦ (ρ n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hρ
  have hz : Tendsto (fun n ↦ A (c n + (ρ n : ℂ))) atTop (𝓝 p) := by
    exact (hAc.tendsto' q p hAq).comp (by simpa only [add_zero] using hc.add hρc)
  have h := ((compact_neck_euclidean_embedding (E := E)).2.continuous.tendsto _).comp
    (hz.prodMk_nhds hv)
  exact h.eventually (Metric.ball_mem_nhds _ hη)

/-- The original compact first interior root attaches to the filled
entry, or leaves one actual positively charged original full-ball probe
on a strict further selection of the same cut. -/
theorem compact_interior_root_mark_or_charged_probe
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {δ : ℝ} {Z : Finset R2} {v w : R2 → X}
    (hWin : NativeSelectedBubbleWindows u σ s δ univ Z v)
    {D' : ContinuationData Ω}
    (hFilled : NativePunctureRemovalOutcome D' (fun _ ↦ L₀) (fun _ ↦ L₁) univ Z v w)
    {p : R2} (hp : p ∈ Z) (hpI : p ∈ openStrip) (hData : CompactBubbleLocalDatum u σ s D' p)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (LInv p)))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {B : ℝ} (hRoot : CompactPhysicalPlaneRoot D' p B (compactSelectedPhysicalGraph u σ s) c ε) :
    ∃ (τ : ℕ → ℕ) (ρ : ℕ → ℝ), StrictMono τ ∧ Tendsto ρ atTop (𝓝 0) ∧ (∀ n, 0 < ρ n) ∧
      Tendsto (fun n ↦ ε (τ n) / ρ n) atTop (𝓝 0) ∧
      ∃ Γ : ℂ → R2 × X, CompactPhysicalSphereAt D' p B Γ ∧
      ∃ bubble : HolomorphicSphere (D'.complexStructure.freezeSmooth (L (LInv p))),
        (∀ z : ℂ, bubble.val (z : OnePoint ℂ) = (Γ z).2) ∧
        (w p = bubble.val OnePoint.infty ∨
          OriginalSelectedNeckCharge u (σ ∘ τ) (s ∘ τ) L interiorNeckAnnulus
            (fun c z ↦ ball z (‖z-c‖/4)) (c ∘ τ) (ε ∘ τ) ρ 1 (1/2)) := by
  have hO : IsOpen (L ⁻¹' openStrip) := (isOpen_Ioo.preimage continuous_snd).preimage Complex.equivRealProdCLM.continuous
  have hOq : LInv p ∈ L ⁻¹' openStrip := by
    change L (LInv p) ∈ openStrip
    rwa [Complex.equivRealProdCLM.apply_symm_apply]
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hOq)
  have hMaps : MapsTo L ((univ : Set ℂ) ∩ ball (LInv p) r) closedStrip :=
    fun _ hz ↦ Ioo_subset_Icc_self (hSub hz.2)
  obtain ⟨τ,ρ,hτ,hρ,hρ₀,hRatio,hOutside⟩ :=
    exists_compact_selected_filled_outer_neck_ray u hWin hFilled hp Complex.equivRealProdCLM.continuous
      Complex.equivRealProdCLM.injective isClosed_univ (Complex.equivRealProdCLM.apply_symm_apply p)
      hr hMaps hc hε hε₀ (fun _ _ ↦ mem_univ _)
  have hDτ : CompactBubbleLocalDatum u (σ ∘ τ) (s ∘ τ) D' p := hτ.tendsto_atTop.eventually hData
  obtain ⟨η,hη,hMatch⟩ :=
    exists_compact_selected_interior_neck_attachment_or_probe u (σ ∘ τ) (s ∘ τ) D' hpI hDτ (w p)
  obtain ⟨Γ,_,_,_,_,hSphere,hVal,_⟩ := hRoot
  have hSphere' := hSphere
  obtain ⟨bubble,_,_,_,hRead,hInf⟩ := hSphere'
  refine ⟨τ,ρ,hτ,hρ₀,hρ,hRatio,Γ,hSphere,bubble,hRead,?_⟩
  let f := selectedBubbleWindowMap u (σ ∘ τ) (s ∘ τ)
  have hCV := compact_affine_values_physical_readback u σ s
    (fun n ↦ planeRescale (c n) (ε n)) (U := univ) hVal.tendstoLocallyUniformlyOn
  have hIn (R : ℝ) (_ : 2*(1 : ℝ) ≤ R) :
      Tendsto (fun n ↦ f n (L (c (τ n) + (ε (τ n)*R : ℝ)))) atTop (𝓝 ((Γ (R : ℂ)).2)) :=
    (tendsto_child_affine_neck_ray (u := fun n ↦ selectedBubbleWindowMap u σ s n ∘ L)
      (c := c) (ε := ε) (R := R) hCV (mem_univ _)).comp hτ.tendsto_atTop
  have hA (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :=
    compact_root_neck_anchor (A := L) Complex.equivRealProdCLM.continuous
      (Complex.equivRealProdCLM.apply_symm_apply p) (hc.comp hτ.tendsto_atTop)
      (by simpa only [zero_mul] using hρ₀.mul_const t) (hOutside t ht) hη
  have hAnch : ∀ᶠ n in atTop, ∀ t ∈ ({1/2,2*(1/2)} : Set ℝ),
      let z := L (c (τ n) + (ρ n*t : ℝ))
      dist (compactNeckEuclideanReadback (z,f n z)) (compactNeckEuclideanReadback (p,w p)) < η := by
    filter_upwards [hA (1/2) (by norm_num [mem_Ioc]), hA (2*(1/2)) (by norm_num [mem_Ioc])]
      with n hn hm t ht
    rcases ht with ht|ht
    ·
      subst t
      exact hn
    ·
      subst t
      exact hm
  exact hMatch (hc.comp hτ.tendsto_atTop) (fun n ↦ hε (τ n)) hρ
    (hε₀.comp hτ.tendsto_atTop) hρ₀ hRatio one_pos (by norm_num) hAnch
    (parent := fun _ ↦ w p) (child := fun r ↦ (Γ (r : ℂ)).2) tendsto_const_nhds
    (hInf.comp compact_neck_real_ray_cocompact)
    (fun t ht ↦ hOutside t ⟨ht.1,ht.2.le.trans (by norm_num)⟩) hIn

/-- The analogous actual first-root alternative on a fixed strip edge,
using the original signed half-ball after the upper or lower frame. -/
theorem compact_boundary_root_mark_or_charged_probe
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {δ : ℝ} {Z : Finset R2} {v w : R2 → X}
    (hWin : NativeSelectedBubbleWindows u σ s δ univ Z v)
    {D' : ContinuationData Ω}
    (hFilled : NativePunctureRemovalOutcome D' (fun _ ↦ L₀) (fun _ ↦ L₁) univ Z v w)
    {p : R2} (hp : p ∈ Z) (top : Bool) (hpE : p.2 = if top then 1 else 0)
    (hBrane : CompactRemovalBraneAt (if top then L₁ else L₀))
    (hData : CompactBubbleLocalDatum u σ s D' p)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (LInv p)))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {B r : ℝ}
    (hRoot : CompactPhysicalBoundaryRoot D' (if top then L₁ else L₀) p B top r
      (compactSelectedPhysicalGraph u σ s) (Complex.re ∘ c) ε) :
    ∃ (τ : ℕ → ℕ) (ρ : ℕ → ℝ), StrictMono τ ∧ Tendsto ρ atTop (𝓝 0) ∧ (∀ n, 0 < ρ n) ∧
      Tendsto (fun n ↦ ε (τ n) / ρ n) atTop (𝓝 0) ∧
      ∃ Γ : ℂ → R2 × X, CompactPhysicalDiscAt D' (if top then L₁ else L₀) p B Γ ∧
      ∃ disc : HolomorphicDisc I (if top then L₁ else L₀) (D'.complexStructure.freezeSmooth (L (LInv p))),
        (∀ z ∈ HP, disc.val ((z - Complex.I) / (z + Complex.I)) = (Γ z).2) ∧
        (w p = disc.val 1 ∨
          OriginalSelectedNeckCharge u (σ ∘ τ) (s ∘ τ) (boundarySourceAffine top p)
            boundaryNeckHalfAnnulus boundaryNeckProbe
              (fun n ↦ compactSignedNeckCenter top p (c (τ n))) (ε ∘ τ) ρ 1 (1/2)) := by
  let A := boundarySourceAffine top p
  let cs (n : ℕ) := compactSignedNeckCenter top p (c n)
  have hAc : Continuous A := (boundarySourceAffine_smooth top p).continuous
  have hA0 : A 0 = p := boundarySourceAffine_zero top p
  have hC : Tendsto cs atTop (𝓝 0) := compactSignedNeckCenter_tendsto top hc
  have hSide (n : ℕ) (t : ℝ) : cs n + (t : ℂ) ∈ HP := by
    change 0 ≤ (cs n + (t : ℂ)).im
    simp [cs,compactSignedNeckCenter_real]
  obtain ⟨τ,ρ,hτ,hρ,hρ₀,hRatio,hOutside⟩ :=
    exists_compact_selected_filled_outer_neck_ray u hWin hFilled hp hAc
      (boundarySourceAffine_injective top p)
      (isClosed_le continuous_const Complex.continuous_im) hA0 one_pos
      (fun _ hz ↦ boundarySourceAffine_mem_strip top hpE le_rfl hz) hC hε hε₀ hSide
  have hDτ : CompactBubbleLocalDatum u (σ ∘ τ) (s ∘ τ) D' p := hτ.tendsto_atTop.eventually hData
  have hBr : w p ∈ (if top then L₁ else L₀) := by
    cases top
    · have h := hFilled.lower_trace p.1
      have eq : (p.1,(0 : ℝ)) = p := Prod.ext rfl hpE.symm
      exact eq ▸ h
    · have h := hFilled.upper_trace p.1
      have eq : (p.1,(1 : ℝ)) = p := Prod.ext rfl hpE.symm
      exact eq ▸ h
  obtain ⟨η,hη,hMatch⟩ :=
    exists_compact_selected_boundary_neck_attachment_or_probe u (σ ∘ τ) (s ∘ τ) D'
      top hBrane hpE hDτ hBr
  obtain ⟨Γ,_,_,_,_,hDisc,hVal,_⟩ := hRoot
  have hDisc' := hDisc
  obtain ⟨disc,_,_,_,hRead,_,_,hInf⟩ := hDisc'
  refine ⟨τ,ρ,hτ,hρ₀,hρ,hRatio,Γ,hDisc,disc,hRead,?_⟩
  let f := selectedBubbleWindowMap u (σ ∘ τ) (s ∘ τ)
  have hCV := compact_affine_values_physical_readback u σ s
    (fun n ↦ boundaryAffine top (c n).re (ε n)) (U := HP) hVal
  have hCVA : TendstoLocallyUniformlyOn
      (fun n ↦ selectedBubbleWindowMap u σ s n ∘ A ∘ planeRescale (cs n) (ε n))
      (Prod.snd ∘ Γ) atTop HP := hCV.congr fun n z _ ↦ by
    change selectedBubbleWindowMap u σ s n (L (boundaryAffine top (c n).re (ε n) z)) =
      selectedBubbleWindowMap u σ s n (A (planeRescale (cs n) (ε n) z))
    exact congrArg (selectedBubbleWindowMap u σ s n) (compactSignedNeck_boundaryAffine top hpE (c n) (ε n) z).symm
  have hIn (R : ℝ) (_ : 2*(1 : ℝ) ≤ R) :
      Tendsto (fun n ↦ f n (A (cs (τ n) + (ε (τ n)*R : ℝ)))) atTop (𝓝 ((Γ (R : ℂ)).2)) :=
    (tendsto_child_affine_neck_ray (u := fun n ↦ selectedBubbleWindowMap u σ s n ∘ A)
      (c := cs) (ε := ε) (R := R) hCVA (by change 0 ≤ (R : ℂ).im; simp)).comp hτ.tendsto_atTop
  have hA (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :=
    compact_root_neck_anchor hAc hA0 (hC.comp hτ.tendsto_atTop)
      (by simpa only [zero_mul] using hρ₀.mul_const t) (hOutside t ht) hη
  have hAnch : ∀ᶠ n in atTop, ∀ t ∈ ({1/2,2*(1/2)} : Set ℝ),
      let z := A (cs (τ n) + (ρ n*t : ℝ))
      dist (compactNeckEuclideanReadback (z,f n z)) (compactNeckEuclideanReadback (p,w p)) < η := by
    filter_upwards [hA (1/2) (by norm_num [mem_Ioc]), hA (2*(1/2)) (by norm_num [mem_Ioc])]
      with n hn hm t ht
    rcases ht with ht|ht
    ·
      subst t
      exact hn
    ·
      subst t
      exact hm
  exact hMatch (hC.comp hτ.tendsto_atTop) (fun n ↦ hε (τ n)) hρ
    (hε₀.comp hτ.tendsto_atTop) hρ₀ hRatio
    (fun n ↦ compactSignedNeckCenter_real top p (c (τ n))) one_pos (by norm_num) hAnch
    (parent := fun _ ↦ w p) (child := fun r ↦ (Γ (r : ℂ)).2) tendsto_const_nhds
    (hInf.comp compact_neck_real_ray_halfPlane)
    (fun t ht ↦ hOutside t ⟨ht.1,ht.2.le.trans (by norm_num)⟩) hIn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_interior_root_mark_or_charged_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_interior_root_mark_or_charged_probe


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mark_or_charged_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mark_or_charged_probe
