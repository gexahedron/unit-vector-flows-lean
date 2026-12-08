module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentReadback
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidual

/-! Same-frame compact parent-child alternative. The actual parent
and child retain their affine source and typed sphere/disc marks.
A failure of the checked small-mass route gives the exact original
charge for a subsequent comparison, not a new bubble. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage
  StableExtraction StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8400000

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

private theorem compact_neck_anchor_from_limits
    {z : ℕ → R2} {v : ℕ → X} {p : R2} {x y : X} {η : ℝ}
    (hz : Tendsto z atTop (𝓝 p)) (hv : Tendsto v atTop (𝓝 y))
    (hNear : dist (compactNeckEuclideanReadback (p,y)) (compactNeckEuclideanReadback (p,x)) < η) :
    ∀ᶠ n in atTop,
      dist (compactNeckEuclideanReadback (z n,v n)) (compactNeckEuclideanReadback (p,x)) < η := by
  have hc := (compact_neck_euclidean_embedding (E := E)).2.continuous
  have h := (hc.tendsto (p,y)).comp (hz.prodMk_nhds hv)
  exact (h.dist tendsto_const_nhds).eventually (Iio_mem_nhds hNear)

private theorem compact_neck_affine_sample_tendsto
    {c : ℕ → ℂ} {ρ : ℕ → ℝ} {p : R2}
    (hc : Tendsto c atTop (𝓝 (LInv p))) (hρ : Tendsto ρ atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ L (c n + (ρ n*t : ℝ))) atTop (𝓝 p) := by
  have hr : Tendsto (fun n ↦ ρ n*t) atTop (𝓝 (0 : ℝ)) := by simpa only [zero_mul] using hρ.mul_const t
  have hs : Tendsto (fun n ↦ ((ρ n*t : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hr
  simpa only [add_zero,Complex.equivRealProdCLM.apply_symm_apply,Function.comp_def] using
    (Complex.equivRealProdCLM.continuous.tendsto _).comp (hc.add hs)

private theorem compact_neck_signed_sample_tendsto
    (upper : Bool) {c : ℕ → ℂ} {ρ : ℕ → ℝ} (p : R2)
    (hc : Tendsto c atTop (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ boundarySourceAffine upper p (c n + (ρ n*t : ℝ))) atTop (𝓝 p) := by
  have hr : Tendsto (fun n ↦ ρ n*t) atTop (𝓝 (0 : ℝ)) := by simpa only [zero_mul] using hρ.mul_const t
  have hs : Tendsto (fun n ↦ ((ρ n*t : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hr
  have hsum : Tendsto (fun n ↦ c n + (ρ n*t : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using hc.add hs
  simpa only [Function.comp_def,boundarySourceAffine_zero] using
    ((boundarySourceAffine_smooth upper p).continuous.tendsto (0 : ℂ)).comp hsum

/-- The actual compact interior child sphere attaches at the filled
relative parent point or supplies a charged original interior probe. -/
theorem exists_compact_interior_descendant_mark_or_charged_probe
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (hp : p ∈ openStrip) (hData : CompactBubbleLocalDatum u σ s D' p)
    (parent : ℂ → X) (q : ℂ) (hParent : ContinuousAt parent q) :
    ∃ η > 0,
    ∀ {d c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      Tendsto c atTop (𝓝 (LInv p)) → (∀ n, 0 < ε n) → (∀ n, 0 < ρ n) →
      Tendsto ε atTop (𝓝 0) → Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0) →
      Tendsto (fun n ↦ (c n-d n)/(ρ n : ℂ)) atTop (𝓝 q) →
      ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ {O : Set ℂ}, IsOpen O →
      ContinuousOn parent O →
      (∀ t ∈ Ioc (0 : ℝ) (2*b), q+(t : ℂ) ∈ O) →
      (TendstoLocallyUniformlyOn
        (fun n ↦ selectedBubbleWindowMap u σ s n ∘ L ∘ planeRescale (d n) (ρ n)) parent atTop O) →
      (∀ t ∈ ({b,2*b} : Set ℝ), dist (compactNeckEuclideanReadback (p,parent (q+(t : ℂ))))
        (compactNeckEuclideanReadback (p,parent q)) < η) →
      ∀ {B : ℝ},
      CompactPhysicalPlaneRoot D' p B (compactSelectedPhysicalGraph u σ s) c ε →
      ∃ Γ : ℂ → R2 × X,
        CompactPhysicalSphereAt D' p B Γ ∧
        ∃ bubble : HolomorphicSphere (D'.complexStructure.freezeSmooth (L (LInv p))),
          (∀ z : ℂ, bubble.val (z : OnePoint ℂ) = (Γ z).2) ∧
          (parent q = bubble.val OnePoint.infty ∨ OriginalSelectedNeckCharge u σ s L interiorNeckAnnulus
            (fun c z ↦ ball z (‖z-c‖/4)) c ε ρ a b) := by
  obtain ⟨η,hη,hMatch⟩ :=
    exists_compact_selected_interior_neck_attachment_or_probe u σ s D' hp hData (parent q)
  refine ⟨η,hη,?_⟩
  intro d c ε ρ hc hε hρ hε₀ hρ₀ hRatio hCent a b ha hb O hO hCont hRay hPV hNear B hB
  obtain ⟨Γ,_,_,_,_,hSphere,hVal,_⟩ := hB
  have hSphere' := hSphere
  obtain ⟨bubble,_,_,_,hRead,hInf⟩ := hSphere'
  let child : ℝ → X := fun r ↦ (Γ (r : ℂ)).2
  let w := selectedBubbleWindowMap u σ s
  have hChild : Tendsto child atTop (𝓝 (bubble.val OnePoint.infty)) :=
    hInf.comp compact_neck_real_ray_cocompact
  have hParent' : Tendsto (fun t : ℝ ↦ parent (q + (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (parent q)) := by
    have hCQ : Continuous (fun t : ℝ ↦ q+(t : ℂ)) := continuous_const.add Complex.continuous_ofReal
    have hq := (hCQ.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0) (a := (0 : ℝ)))
    exact hParent.tendsto.comp (by simpa only [Complex.ofReal_zero,add_zero] using hq)
  have hOutside (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (2*b)) :
      Tendsto (fun n ↦ w n (L (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent (q+(t : ℂ)))) :=
    tendsto_parent_affine_neck_ray (u := fun n ↦ w n ∘ L) hO (fun n ↦ (hρ n).ne') hCent hPV hCont (hRay t ht)
  have hA (t : ℝ) (ht : t ∈ ({b,2*b} : Set ℝ)) :
      ∀ᶠ n in atTop, let z := L (c n + (ρ n*t : ℝ))
        dist (compactNeckEuclideanReadback (z,w n z)) (compactNeckEuclideanReadback (p,parent q)) < η := by
    have ht' : t ∈ Ioc (0 : ℝ) (2*b) := by
      rcases ht with hi|hi <;> subst t
      · exact ⟨hb,by linarith⟩
      · exact ⟨by positivity,le_rfl⟩
    exact compact_neck_anchor_from_limits (compact_neck_affine_sample_tendsto hc hρ₀ t)
      (hOutside t ht') (hNear t ht)
  have hAnchor : ∀ᶠ n in atTop, ∀ t ∈ ({b,2*b} : Set ℝ), let z := L (c n + (ρ n*t : ℝ))
      dist (compactNeckEuclideanReadback (z,w n z)) (compactNeckEuclideanReadback (p,parent q)) < η := by
    filter_upwards [hA b (by simp),hA (2*b) (by simp)] with n hOne hTwo t ht
    rcases ht with he|he <;> subst t
    · exact hOne
    · exact hTwo
  have hCV := compact_affine_values_physical_readback u σ s
    (fun n ↦ planeRescale (c n) (ε n)) (U := univ) hVal.tendstoLocallyUniformlyOn
  have hIn (R : ℝ) (_ : 2*a ≤ R) :
      Tendsto (fun n ↦ w n (L (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R)) :=
    tendsto_child_affine_neck_ray (u := fun n ↦ w n ∘ L) (c := c) (ε := ε) (R := R) hCV (mem_univ _)
  have hEq := hMatch hc hε hρ hε₀ hρ₀ hRatio ha hb hAnchor hParent' hChild
    (fun t ht ↦ hOutside t ⟨ht.1,ht.2.le.trans (by linarith)⟩) hIn
  exact ⟨Γ,hSphere,bubble,hRead,hEq⟩

/-- The same exact relation on the actual fixed boundary branch and
literal upper/lower signed chart, keeping its Cayley boundary mark. -/
theorem exists_compact_boundary_descendant_mark_or_charged_probe
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    (top : Bool) (hBrane : CompactRemovalBraneAt (if top then L₁ else L₀))
    {p : R2} (hp : p.2 = if top then 1 else 0) (hData : CompactBubbleLocalDatum u σ s D' p)
    (parent : ℂ → X) (q : ℂ) (hq : q.im = 0)
    (hParent : ContinuousWithinAt parent HP q) (hBr : parent q ∈ (if top then L₁ else L₀)) :
    let B := boundarySourceAffine top p
    ∃ η > 0,
    ∀ {d c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      Tendsto c atTop (𝓝 (LInv p)) → (∀ n, 0 < ε n) → (∀ n, 0 < ρ n) →
      Tendsto ε atTop (𝓝 0) → Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0) → (∀ n, (d n).im = 0) →
      Tendsto (fun n ↦ (compactSignedNeckCenter top p (c n)-d n)/(ρ n : ℂ)) atTop (𝓝 q) →
      ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ {O : Set ℂ}, IsOpen O →
      ContinuousOn parent (HP ∩ O) →
      (∀ t ∈ Ioc (0 : ℝ) (2*b), q+(t : ℂ) ∈ O) →
      (TendstoLocallyUniformlyOn
        (fun n ↦ selectedBubbleWindowMap u σ s n ∘ B ∘ planeRescale (d n) (ρ n))
        parent atTop (HP ∩ O)) →
      (∀ t ∈ ({b,2*b} : Set ℝ), dist (compactNeckEuclideanReadback (p,parent (q+(t : ℂ))))
        (compactNeckEuclideanReadback (p,parent q)) < η) →
      ∀ {A r : ℝ},
      CompactPhysicalBoundaryRoot D' (if top then L₁ else L₀) p A top r
        (compactSelectedPhysicalGraph u σ s) (Complex.re ∘ c) ε →
      ∃ Γ : ℂ → R2 × X,
        CompactPhysicalDiscAt D' (if top then L₁ else L₀) p A Γ ∧
        ∃ disc : HolomorphicDisc I (if top then L₁ else L₀) (D'.complexStructure.freezeSmooth (L (LInv p))),
          (∀ z ∈ HP, disc.val ((z - Complex.I) / (z + Complex.I)) = (Γ z).2) ∧
          (parent q = disc.val 1 ∨ OriginalSelectedNeckCharge u σ s B
            boundaryNeckHalfAnnulus boundaryNeckProbe (compactSignedNeckCenter top p ∘ c) ε ρ a b) := by
  let B := boundarySourceAffine top p
  obtain ⟨η,hη,hMatch⟩ :=
    exists_compact_selected_boundary_neck_attachment_or_probe u σ s D' top hBrane hp hData hBr
  refine ⟨η,hη,?_⟩
  intro d c ε ρ hc hε hρ hε₀ hρ₀ hRatio hdReal hCent a b ha hb O hO hCont hRay hPV hNear A r hB
  obtain ⟨Γ,_,_,_,_,hDisc,hVal,_⟩ := hB
  have hDisc' := hDisc
  obtain ⟨disc,_,_,_,hRead,_,_,hInf⟩ := hDisc'
  let cs (n : ℕ) := compactSignedNeckCenter top p (c n)
  let child : ℝ → X := fun r ↦ (Γ (r : ℂ)).2
  let w := selectedBubbleWindowMap u σ s
  have hChild : Tendsto child atTop (𝓝 (disc.val 1)) := hInf.comp compact_neck_real_ray_halfPlane
  have hQray : Tendsto (fun t : ℝ ↦ q + (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[HP] q) := by
    have hq' : Tendsto (fun t : ℝ ↦ q + (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 q) := by
      have hCQ : Continuous (fun t : ℝ ↦ q+(t : ℂ)) := continuous_const.add Complex.continuous_ofReal
      simpa only [Complex.ofReal_zero,add_zero] using hCQ.tendsto (0 : ℝ)
    refine tendsto_nhdsWithin_iff.2 ⟨hq'.mono_left nhdsWithin_le_nhds,Eventually.of_forall fun t ↦ ?_⟩
    change 0 ≤ (q+(t : ℂ)).im
    simp [hq]
  have hParent' := hParent.tendsto.comp hQray
  have hOutside (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (2*b)) :
      Tendsto (fun n ↦ w n (B (cs n + (ρ n*t : ℝ)))) atTop (𝓝 (parent (q+(t : ℂ)))) := by
    have hSites : q+(t : ℂ) ∈ HP ∩ O := by
      refine ⟨?_,hRay t ht⟩
      change 0 ≤ (q+(t : ℂ)).im
      simp [hq]
    have hRel : ∀ᶠ n in atTop, (cs n-d n)/(ρ n : ℂ)+(t : ℂ) ∈ HP ∩ O := by
      filter_upwards [(hCent.add_const (t : ℂ)).eventually (hO.mem_nhds hSites.2)] with n hn
      refine ⟨?_,hn⟩
      change 0 ≤ ((cs n-d n)/(ρ n : ℂ)+(t : ℂ)).im
      simp [Complex.div_im,cs,compactSignedNeckCenter_real,hdReal n]
    exact tendsto_parent_affine_neck_ray_of_relative (f := fun n ↦ w n ∘ B) (fun n ↦ (hρ n).ne') hCent hPV hCont hSites hRel
  have hA (t : ℝ) (ht : t ∈ ({b,2*b} : Set ℝ)) :
      ∀ᶠ n in atTop, let z := B (cs n + (ρ n*t : ℝ))
        dist (compactNeckEuclideanReadback (z,w n z)) (compactNeckEuclideanReadback (p,parent q)) < η := by
    have ht' : t ∈ Ioc (0 : ℝ) (2*b) := by
      rcases ht with hi|hi <;> subst t
      · exact ⟨hb,by linarith⟩
      · exact ⟨by positivity,le_rfl⟩
    exact compact_neck_anchor_from_limits
      (compact_neck_signed_sample_tendsto top p (compactSignedNeckCenter_tendsto top hc) hρ₀ t)
      (hOutside t ht') (hNear t ht)
  have hAnchor : ∀ᶠ n in atTop, ∀ t ∈ ({b,2*b} : Set ℝ), let z := B (cs n + (ρ n*t : ℝ))
      dist (compactNeckEuclideanReadback (z,w n z)) (compactNeckEuclideanReadback (p,parent q)) < η := by
    filter_upwards [hA b (by simp),hA (2*b) (by simp)] with n hOne hTwo t ht
    rcases ht with he|he <;> subst t
    · exact hOne
    · exact hTwo
  have hCV := compact_affine_values_physical_readback u σ s
    (fun n ↦ boundaryAffine top (c n).re (ε n)) (U := HP) hVal
  have hCVA : TendstoLocallyUniformlyOn (fun n ↦ w n ∘ B ∘ planeRescale (cs n) (ε n))
      (Prod.snd ∘ Γ) atTop HP := hCV.congr fun n z _ ↦ by
    change w n (L (boundaryAffine top (c n).re (ε n) z)) =
      w n (B (planeRescale (cs n) (ε n) z))
    exact congrArg (w n) (compactSignedNeck_boundaryAffine top hp (c n) (ε n) z).symm
  have hIn (R : ℝ) (_ : 2*a ≤ R) :
      Tendsto (fun n ↦ w n (B (cs n + (ε n*R : ℝ)))) atTop (𝓝 (child R)) :=
    tendsto_child_affine_neck_ray (u := fun n ↦ w n ∘ B) (c := cs) (ε := ε) (R := R) hCVA (by change 0 ≤ (R : ℂ).im; simp)
  have hEq := hMatch (compactSignedNeckCenter_tendsto top hc) hε hρ hε₀ hρ₀ hRatio
    (fun n ↦ compactSignedNeckCenter_real top p (c n)) ha hb hAnchor hParent' hChild
    (fun t ht ↦ hOutside t ⟨ht.1,ht.2.le.trans (by linarith)⟩) hIn
  exact ⟨Γ,hDisc,disc,hRead,hEq⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_interior_descendant_mark_or_charged_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_interior_descendant_mark_or_charged_probe


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_boundary_descendant_mark_or_charged_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_boundary_descendant_mark_or_charged_probe
