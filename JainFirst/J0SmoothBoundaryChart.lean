module

public import JainFirst.J0SobolevBoundaryChart
import all JainFirst.DiscSobolevComposition
import all JainFirst.DiscSobolevBoundaryChart
import all JainFirst.DiscLinearization

/-!
# Smooth Sobolev boundary charts for arbitrary defining-map discs

Smooth superposition is smooth in the full first-order Sobolev graph norm. The inverse
function construction therefore supplies smooth normalized boundary charts. The inverse
is restricted to the open set where its forward derivative is invertible, so one common
chart is smooth in every order. The base disc is arbitrary in the fixed target chart.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

private abbrev K := closedBall (0 : ℂ) 1

private theorem smooth_closedSubmodule {D F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Submodule ℝ F} (hS : IsClosed (S : Set F)) {f : D → S}
    (hf : ContDiff ℝ ∞ (fun x ↦ (f x : F))) : ContDiff ℝ ∞ f := by
  have hq := hf.ftaylorSeries
  obtain ⟨q, hq'⟩ := S.subtypeₗᵢ.exists_hasFTaylorSeriesUpTo_of_comp hq
    (fun m hm x v ↦ by
      exact ⟨⟨_, hq.apply_mem_of_range_subset hS
        (by rintro _ ⟨x, rfl⟩; exact (f x).2) m hm x v⟩, rfl⟩)
  exact hq'.contDiff

section Composition

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

private theorem smooth_graphRepresentative (hp : 2 < p) :
    ContDiff ℝ ∞ (graphRepresentative (E := E) hp) :=
  contDiff_const.add ((ContinuousLinearMap.compLeftContinuous ℝ K
    (ContinuousLinearMap.inr ℝ ℂ E)).contDiff.comp
      (representativeL (E := E) (q := p) hp).contDiff)

private theorem smooth_composeField {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hp : 2 < p) {g : ℂ × E → G} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (composeField hp g hg.continuous) :=
  (ContinuousMap.contDiff_postcomp (⊤ : ℕ∞) ⟨g, hg.continuous⟩ hg).comp
    (smooth_graphRepresentative hp)

omit [FiniteDimensional ℝ F] in
/-- Smooth domain-dependent superposition is smooth in the full Sobolev graph norm. -/
theorem smooth_discCompose (hp : 2 < p) (g : ℂ × E → F) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (discCompose hp g (hg.of_le (by simp))) := by
  let hg₂ : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hD : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hV : ContDiff ℝ ∞ (composeValue hp g hg₂) :=
    (fieldLpL (F := F) p).contDiff.comp (smooth_composeField hp hg)
  have hfirst : ContDiff ℝ ∞
      (firstJetL (E := E) (F := F) : (ℂ × E →L[ℝ] F) → (ℂ →L[ℝ] F)) :=
    ContinuousLinearMap.contDiff _
  have hsecond : ContDiff ℝ ∞
      (secondJetL (E := E) (F := F) :
        (ℂ × E →L[ℝ] F) → (ℂ →L[ℝ] E) →L[ℝ] (ℂ →L[ℝ] F)) :=
    ContinuousLinearMap.contDiff _
  have h₁ := smooth_composeField hp (hfirst.comp hD)
  have h₂ := smooth_composeField hp (hsecond.comp hD)
  have hBilin : ContDiff ℝ ∞
      (applyFieldL p : C(K, (ℂ →L[ℝ] E) →L[ℝ] (ℂ →L[ℝ] F)) →
        DiscLp (ℂ →L[ℝ] E) p →L[ℝ] DiscLp (ℂ →L[ℝ] F) p) :=
    ContinuousLinearMap.contDiff _
  have hDer : ContDiff ℝ ∞ (composeDerivative hp g hg₂) :=
    ((fieldLpL (F := ℂ →L[ℝ] F) p).contDiff.comp h₁).add
      ((hBilin.comp h₂).clm_apply
        (derivativeL (E := E) (p := (p : ℝ≥0∞))).contDiff)
  apply smooth_closedSubmodule
    (weakDerivStepSubmodule volume disc p (ContinuousLinearMap.id ℝ (DiscLp F p))).isClosed
  let J := WithLp.prodContinuousLinearEquiv 2 ℝ (DiscLp F p) (DiscLp (ℂ →L[ℝ] F) p)
  change ContDiff ℝ ∞ (fun u ↦ J.symm (composeValue hp g hg₂ u, composeDerivative hp g hg₂ u))
  exact J.symm.contDiff.comp (hV.prodMk hDer)

end Composition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- A smooth flattening constructs one normalized Sobolev boundary chart which is
smooth in every order on its source. -/
theorem exists_smooth_boundaryChart_of_flattening (hp : 2 < p) (Λ : Circle → Submodule ℝ E)
    (L : Set E) (a : boundaryMapSet hp L) (g : ℂ × E → E) (hg : ContDiff ℝ ∞ g)
    (hzero : ∀ z ∈ closedBall (0 : ℂ) 1, g (z, 0) = 0)
    (hnorm : ∀ z ∈ closedBall (0 : ℂ) 1,
      HasFDerivAt (fun v ↦ g (z, v)) (ContinuousLinearMap.id ℝ E) 0)
    (hboundary : ∀ (w : Circle) (v : E),
      g (w, v) ∈ Λ w ↔ representativeL hp a.1 (circleInclusion w) + v ∈ L) :
    ∃ e : OpenPartialHomeomorph (boundaryModel hp Λ) (boundaryMapSet hp L),
      0 ∈ e.source ∧ e 0 = a ∧
      ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).1) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).1) (boundaryModel hp Λ).subtypeL 0 := by
  let W : Type := DiscW1p E (p : ℝ≥0∞)
  let f : W → W := fun u ↦ discCompose hp g (hg.of_le (by simp)) (u - a.1)
  have hC : ContDiff ℝ ∞ f :=
    (smooth_discCompose hp g hg).comp (contDiff_id.sub contDiff_const)
  have hf₀ : f a.1 = 0 := by
    simpa only [f, sub_self] using discCompose_zero hp g (hg.of_le (by simp)) hzero
  have hD : HasFDerivAt f (ContinuousLinearMap.id ℝ W) a.1 := by
    have hN : HasFDerivAt (discCompose hp g (hg.of_le (by simp))) (ContinuousLinearMap.id ℝ W)
        ((fun u : W ↦ u - a.1) a.1) := by
      simpa only [sub_self] using hasFDerivAt_discCompose_zero hp g (hg.of_le (by simp)) hnorm
    have hsub : HasFDerivAt (fun u : W ↦ u - a.1)
        (ContinuousLinearMap.id ℝ W) a.1 := by
      simpa only [id_eq] using (hasFDerivAt_id (𝕜 := ℝ) a.1).sub_const a.1
    simpa only [f, Function.comp_def, ContinuousLinearMap.comp_id] using
      hN.comp (f := fun u : W ↦ u - a.1) a.1 hsub
  have hflat (u : W) : f u ∈ boundaryModel hp Λ ↔ u ∈ boundaryMapSet hp L := by
    rw [mem_boundarySubmodule]
    change (∀ w : Circle, representativeL hp (f u) (circleInclusion w) ∈ Λ w) ↔
      ∀ w : Circle, representativeL hp u (circleInclusion w) ∈ L
    apply forall_congr'
    intro w
    have hr : representativeL hp (f u) (circleInclusion w) =
        g (w, representativeL hp u (circleInclusion w) -
          representativeL hp a.1 (circleInclusion w)) := by
      simpa only [f, map_sub, ContinuousMap.sub_apply, circleInclusion] using
        representativeL_discCompose hp g (hg.of_le (by simp)) (u - a.1) (circleInclusion w)
    rw [hr, hboundary]
    simp only [add_sub_cancel]
  let hs := hC.contDiffAt.hasStrictFDerivAt hD (by simp)
  let e₀ := hs.toOpenPartialHomeomorph (f' := ContinuousLinearEquiv.refl ℝ W) f
  have he₀ : (e₀ : W → W) = f := hs.toOpenPartialHomeomorph_coe
  have ha₀ : a.1 ∈ e₀.source :=
    hs.mem_toOpenPartialHomeomorph_source (f' := ContinuousLinearEquiv.refl ℝ W)
  have ht₀ : (0 : W) ∈ e₀.target := by
    have h := e₀.map_source ha₀
    rwa [he₀, hf₀] at h
  have hinv₀ : e₀.symm 0 = a.1 := by
    have h := e₀.left_inv ha₀
    rwa [he₀, hf₀] at h
  have hID : HasFDerivAt e₀.symm (ContinuousLinearMap.id ℝ W) 0 := by
    have h := (hs.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ W)).hasFDerivAt
    change HasFDerivAt e₀.symm (ContinuousLinearMap.id ℝ W) (f a.1) at h
    rwa [hf₀] at h
  let U : Set W := {x | (fderiv ℝ f x).IsInvertible}
  have hU : IsOpen U :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
      (hC.continuous_fderiv (by simp))
  have haU : a.1 ∈ U := by
    change (fderiv ℝ f a.1).IsInvertible
    rw [hD.fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ W, rfl⟩
  let V := e₀.target ∩ e₀.symm ⁻¹' U
  have hV : IsOpen V := e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target hU
  have hV₀ : (0 : W) ∈ V := ⟨ht₀, by
    change e₀.symm 0 ∈ U
    rwa [hinv₀]⟩
  have hIU : ContDiffOn ℝ ∞ e₀.symm V := by
    intro y hy
    obtain ⟨A, hA⟩ := hy.2
    apply ContDiffAt.contDiffWithinAt
    apply e₀.contDiffAt_symm (f₀' := A) hy.1
    · rw [he₀, hA]
      exact (hC.differentiable (by simp) _).hasFDerivAt
    · rw [he₀]
      exact hC.contDiffAt
  let e₁ := e₀.symm.restrOpen V hV
  have h₁₀ : (0 : W) ∈ e₁.source := ⟨ht₀, hV₀⟩
  have hST : ∀ x ∈ e₁.source,
      x ∈ (boundaryModel hp Λ : Set W) ↔ e₁ x ∈ boundaryMapSet hp L := by
    intro x hx
    have hright : f (e₁ x) = x := by
      have h := e₀.right_inv hx.1
      rwa [he₀] at h
    have h := hflat (e₁ x)
    rwa [hright] at h
  let e := restrictBoundary e₁ (boundaryModel hp Λ) (boundaryMapSet hp L) 0 a hST
  have he₀ : (0 : boundaryModel hp Λ) ∈ e.source := h₁₀
  have heval (ξ : boundaryModel hp Λ) (hξ : ξ ∈ e.source) : (e ξ).1 = e₀.symm ξ.1 :=
    restrictBoundary_apply e₁ _ _ 0 a hST ξ hξ
  refine ⟨e, he₀, Subtype.ext ((heval 0 he₀).trans hinv₀), ?_, ?_⟩
  · have hmap : MapsTo (fun ξ : boundaryModel hp Λ ↦ ξ.1) e.source V :=
      fun ξ hξ ↦ (show ξ.1 ∈ e₁.source from hξ).2
    have hCin : ContDiffOn ℝ ∞ (fun ξ : boundaryModel hp Λ ↦ e₀.symm ξ.1) e.source :=
      hIU.comp (boundaryModel hp Λ).subtypeL.contDiff.contDiffOn hmap
    apply hCin.congr
    intro ξ hξ
    exact heval ξ hξ
  · have h := hID.comp 0 (boundaryModel hp Λ).subtypeL.hasFDerivAt
    apply h.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds he₀] with ξ hξ
    exact heval ξ hξ

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A smooth defining map and smooth right inverses along an arbitrary boundary
loop give a smooth normalized Sobolev boundary chart. -/
theorem exists_smooth_boundaryChart_of_definingMap (hp : 2 < p) (m : E → G)
    (hm : ContDiff ℝ ∞ m) (b : ℂ → E) (hb : ContDiff ℝ ∞ b)
    (a : boundaryMapSet hp {x | m x = 0})
    (ha : ∀ z : closedBall (0 : ℂ) 1, representativeL hp a.1 z = b z)
    (R : ℂ → G →L[ℝ] E) (hR : ContDiff ℝ ∞ R)
    (hRI : ∀ w : Circle,
      (fderiv ℝ m (b w)).comp (R w) = ContinuousLinearMap.id ℝ G) :
    ∃ e : OpenPartialHomeomorph
        (boundaryModel hp (fun w ↦ (fderiv ℝ m (b w)).ker))
        (boundaryMapSet hp {x | m x = 0}),
      0 ∈ e.source ∧ e 0 = a ∧
      ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).1) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).1)
        (boundaryModel hp (fun w ↦ (fderiv ℝ m (b w)).ker)).subtypeL 0 := by
  let g : ℂ × E → E := fun x ↦ x.2 + R x.1
    (m (b x.1 + x.2) - m (b x.1) - fderiv ℝ m (b x.1) x.2)
  have hg : ContDiff ℝ ∞ g := by
    have hb₂ : ContDiff ℝ ∞ (fun x : ℂ × E ↦ b x.1) :=
      (hb.of_le (by simp)).comp contDiff_fst
    have hm₂ : ContDiff ℝ ∞ m := hm.of_le (by simp)
    have hDm : ContDiff ℝ ∞ (fun x : ℂ × E ↦ fderiv ℝ m (b x.1)) :=
      (hm.fderiv_right (by simp)).comp hb₂
    exact contDiff_snd.add (((hR.of_le (by simp)).comp contDiff_fst).clm_apply
      (((hm₂.comp (hb₂.add contDiff_snd)).sub (hm₂.comp hb₂)).sub
        (hDm.clm_apply contDiff_snd)))
  have hzero : ∀ z ∈ closedBall (0 : ℂ) 1, g (z, 0) = 0 := by
    intro z _
    simp [g]
  have hnorm : ∀ z ∈ closedBall (0 : ℂ) 1,
      HasFDerivAt (fun v ↦ g (z, v)) (ContinuousLinearMap.id ℝ E) 0 := by
    intro z _
    let D := fderiv ℝ m (b z)
    have h₁ : HasFDerivAt (fun v ↦ m (b z + v)) D 0 := by
      have hM : HasFDerivAt m D ((fun v : E ↦ b z + v) 0) := by
        simpa only [D, add_zero] using ((hm.differentiable (by simp)) (b z)).hasFDerivAt
      simpa only [Function.comp_def, Pi.add_apply, id_eq, zero_add,
        ContinuousLinearMap.comp_id] using hM.comp 0
        ((hasFDerivAt_const (b z) (0 : E)).add (hasFDerivAt_id 0))
    have h₂ : HasFDerivAt
        (fun v ↦ m (b z + v) - m (b z) - D v) (0 : E →L[ℝ] G) 0 := by
      simpa only [sub_self, Pi.sub_def] using (h₁.sub_const (m (b z))).sub D.hasFDerivAt
    simpa only [g, D, ContinuousLinearMap.comp_zero, add_zero, Function.comp_def,
      Pi.add_def, id_eq] using
      (hasFDerivAt_id (0 : E)).add ((R z).hasFDerivAt.comp 0 h₂)
  apply exists_smooth_boundaryChart_of_flattening hp _ _ a g hg hzero hnorm
  intro w v
  have hm₀ : m (b w) = 0 := by
    simpa only [mem_ofPred_eq, ha, circleInclusion] using a.2 w
  have hgD : fderiv ℝ m (b w) (g (w, v)) = m (b w + v) := by
    change fderiv ℝ m (b w) (v + R w
      (m (b w + v) - m (b w) - fderiv ℝ m (b w) v)) = _
    rw [map_add, ← ContinuousLinearMap.comp_apply, hRI w,
      ContinuousLinearMap.id_apply, hm₀]
    abel
  change fderiv ℝ m (b w) (g (w, v)) = 0 ↔ _
  rw [hgD, ha]
  rfl

variable [FiniteDimensional ℝ G]

/-- Boundary surjectivity alone constructs a smooth chart at an arbitrary smooth disc
in a fixed target chart. The smooth right-inverse family is constructed automatically. -/
theorem exists_smooth_boundaryChart_of_regular_definingMap (hp : 2 < p) (m : E → G)
    (hm : ContDiff ℝ ∞ m) (b : ℂ → E) (hb : ContDiff ℝ ∞ b)
    (a : boundaryMapSet hp {x | m x = 0})
    (ha : ∀ z : closedBall (0 : ℂ) 1, representativeL hp a.1 z = b z)
    (hsurj : ∀ w : Circle, Surjective (fderiv ℝ m (b w))) :
    ∃ e : OpenPartialHomeomorph
        (boundaryModel hp (fun w ↦ (fderiv ℝ m (b w)).ker))
        (boundaryMapSet hp {x | m x = 0}),
      0 ∈ e.source ∧ e 0 = a ∧
      ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).1) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).1)
        (boundaryModel hp (fun w ↦ (fderiv ℝ m (b w)).ker)).subtypeL 0 := by
  have hT : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ m (b z)) :=
    (hm.fderiv_right (by simp)).comp hb
  obtain ⟨R, hR, hRI⟩ := exists_smooth_rightInverse_on_isClosed _ hT isClosed_sphere
    (fun z hz ↦ hsurj ⟨z, hz⟩)
  exact exists_smooth_boundaryChart_of_definingMap hp m hm b hb a ha
    R hR (fun w ↦ hRI w w.2)

/-- A smooth disc with regular defining-map boundary supplies its Sobolev base map
and a smooth normalized boundary chart, without a representative as an extra input. -/
theorem exists_smooth_boundaryChart_at_regular_definingMap (hp : 2 < p) (m : E → G)
    (hm : ContDiff ℝ ∞ m) (b : ℂ → E) (hb : ContDiff ℝ ∞ b)
    (hboundary : ∀ w : Circle, m (b w) = 0)
    (hsurj : ∀ w : Circle, Surjective (fderiv ℝ m (b w))) :
    ∃ (a : boundaryMapSet hp {x | m x = 0})
      (e : OpenPartialHomeomorph
        (boundaryModel hp (fun w ↦ (fderiv ℝ m (b w)).ker))
        (boundaryMapSet hp {x | m x = 0})),
      (∀ z : closedBall (0 : ℂ) 1, representativeL hp a.1 z = b z) ∧
      0 ∈ e.source ∧ e 0 = a ∧
      ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).1) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).1)
        (boundaryModel hp (fun w ↦ (fderiv ℝ m (b w)).ker)).subtypeL 0 := by
  obtain ⟨u, hu, -⟩ := exists_of_contDiff (p := (p : ℝ≥0∞)) (hb.of_le (by simp))
  have hrep (z : closedBall (0 : ℂ) 1) : representativeL hp u z = b z :=
    representativeL_eq_of_ae_eq hp u hb.continuous.continuousOn hu z
  let a : boundaryMapSet hp {x | m x = 0} := ⟨u, fun w ↦ by
    change m (representativeL hp u (circleInclusion w)) = 0
    rw [hrep]
    exact hboundary w⟩
  obtain ⟨e, h0, hbase, hC, hlin⟩ :=
    exists_smooth_boundaryChart_of_regular_definingMap hp m hm b hb a hrep hsurj
  exact ⟨a, e, hrep, h0, hbase, hC, hlin⟩

variable {Λ : Circle → Submodule ℝ E}

set_option maxHeartbeats 4000000 in
/-- A smooth normalized boundary chart with a regular Fredholm tangent operator has
an expected-dimension solution chart whose inverse inclusion is smooth at the origin. -/
theorem exists_smooth_chartDbar_zeroChart (hp : 2 < p)
    {Φ : boundarySubmodule hp id Λ → DiscW1p E p}
    {U : Set (boundarySubmodule hp id Λ)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hC : ContDiffOn ℝ ∞ Φ U)
    (hlin : HasFDerivAt Φ (boundarySubmodule hp id Λ).subtypeL 0)
    (hz : chartDbar Φ 0 = 0)
    (hF : (boundaryDbarL hp id Λ).IsFredholm)
    (hS : Function.Surjective (boundaryDbarL hp id Λ))
    {d : ℕ} (hi : (boundaryDbarL hp id Λ).index = d) :
    ∃ e : OpenPartialHomeomorph {ξ | chartDbar Φ ξ = 0} (Fin d → ℝ),
      (⟨0, hz⟩ : {ξ | chartDbar Φ ξ = 0}) ∈ e.source ∧ e ⟨0, hz⟩ = 0 ∧ 0 ∈ e.target ∧
      ContDiffAt ℝ ∞ (fun k ↦ (e.symm k).1) 0 := by
  have hD := hasFDerivAt_chartDbar hlin
  have hC' : ContDiffOn ℝ ∞ (chartDbar Φ) U :=
    (dbarL (E := E) (p := (p : ℝ≥0∞))).contDiff.comp_contDiffOn hC
  have hstrict : HasStrictFDerivAt (chartDbar Φ) (boundaryDbarL hp id Λ) 0 := by
    rw [← hD.fderiv]
    exact (hC'.contDiffAt (hU.mem_nhds h0)).hasStrictFDerivAt_fderiv (by simp)
  have hd := (ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ hS).2 hi
  let e := levelSetChartModel hstrict (LinearMap.range_eq_top.2 hS) hF.closedComplemented_ker
    hF.finite_ker hd hz
  refine ⟨e, mem_levelSetChartModel_source _ _ _ _ _ _,
    levelSetChartModel_apply_self _ _ _ _ _ _, mem_levelSetChartModel_target _ _ _ _ _ _, ?_⟩
  let g : (boundaryDbarL hp id Λ).ker → boundarySubmodule hp id Λ := fun k ↦
    (levelSetChart hstrict (LinearMap.range_eq_top.2 hS) hF.closedComplemented_ker hz).symm k
      |>.1
  have hc : ContDiffAt ℝ ∞ g 0 := contDiffAt_coe_levelSetChart_symm hstrict
    (hC'.contDiffAt (hU.mem_nhds h0)) (LinearMap.range_eq_top.2 hS) hF.closedComplemented_ker hz
  have he : (fun k ↦ (e.symm k).1) = fun k ↦
      ((levelSetChart hstrict (LinearMap.range_eq_top.2 hS) hF.closedComplemented_ker hz).symm
        (((boundaryDbarL hp id Λ).kerModelEquiv hF.finite_ker hd).symm k)).1 := by
    funext k
    exact congrArg Subtype.val (levelSetChartModel_symm_apply _ _ _ _ _ _ k)
  rw [he]
  let κ := (boundaryDbarL hp id Λ).kerModelEquiv hF.finite_ker hd
  have hc0 : ContDiffAt ℝ ∞ g (κ.symm 0) := by simpa only [map_zero] using hc
  exact hc0.comp 0 κ.symm.contDiff.contDiffAt


end JainFirst.DiscSobolev
