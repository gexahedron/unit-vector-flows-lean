module

public import JainFirst.DiscLinearization
public import JainFirst.DiscSobolevComposition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import all JainFirst.DiscLinearization
import all JainFirst.DiscSobolev

/-!
# Normalized boundary charts from a smooth flattening

A domain-dependent flattening with identity fibre derivative induces a `C¹` local
diffeomorphism of the ambient Sobolev graph. Restricting its inverse to the tangent trace
space constructs a normalized chart of the actual nonlinear boundary-map space.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal NNReal ContDiff

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

private def restrictBoundary {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    (e : OpenPartialHomeomorph V W) (S : Set V) (T : Set W) (s₀ : S) (t₀ : T)
    (hST : ∀ x ∈ e.source, x ∈ S ↔ e x ∈ T) : OpenPartialHomeomorph S T := by
  classical
  let f : S → T := fun x ↦ if h : e x.1 ∈ T then ⟨e x.1, h⟩ else t₀
  let g : T → S := fun y ↦ if h : e.symm y.1 ∈ S then ⟨e.symm y.1, h⟩ else s₀
  have hf (x : S) (hx : x.1 ∈ e.source) : (f x).1 = e x.1 := by
    simp only [f, dite_eq_left ((hST x.1 hx).1 x.2)]
  have hg (y : T) (hy : y.1 ∈ e.target) : (g y).1 = e.symm y.1 := by
    have h : e.symm y.1 ∈ S := (hST _ (e.map_target hy)).2 (by
      rw [e.right_inv hy]
      exact y.2)
    simp only [g, dite_eq_left h]
  exact
    { toFun := f
      invFun := g
      source := Subtype.val ⁻¹' e.source
      target := Subtype.val ⁻¹' e.target
      map_source' := fun x hx ↦ by
        change (f x).1 ∈ e.target
        rw [hf x hx]
        exact e.map_source hx
      map_target' := fun y hy ↦ by
        change (g y).1 ∈ e.source
        rw [hg y hy]
        exact e.map_target hy
      left_inv' := fun x hx ↦ Subtype.ext <| by
        rw [hg (f x) (by rw [hf x hx]; exact e.map_source hx), hf x hx, e.left_inv hx]
      right_inv' := fun y hy ↦ Subtype.ext <| by
        rw [hf (g y) (by rw [hg y hy]; exact e.map_target hy), hg y hy, e.right_inv hy]
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage continuous_subtype_val
      continuousOn_toFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2 <|
        (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ h ↦ h).congr
          (fun x hx ↦ hf x hx)
      continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2 <|
        (e.symm.continuousOn.comp continuous_subtype_val.continuousOn fun _ h ↦ h).congr
          (fun y hy ↦ hg y hy) }

private theorem restrictBoundary_apply {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    (e : OpenPartialHomeomorph V W) (S : Set V) (T : Set W) (s₀ : S) (t₀ : T)
    (hST : ∀ x ∈ e.source, x ∈ S ↔ e x ∈ T) (x : S) (hx : x.1 ∈ e.source) :
    (restrictBoundary e S T s₀ t₀ hST x).1 = e x.1 := by
  classical
  simp only [restrictBoundary, OpenPartialHomeomorph.coe_mk,
    dite_eq_left ((hST x.1 hx).1 x.2)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- A globally `C²` flattening with normalized fibre derivative and the exact boundary
equivalence constructs the normalized `C¹` Sobolev chart. All geometric assumptions are
pointwise finite-dimensional statements about the supplied flattening. -/
theorem exists_boundaryChart_of_flattening (hp : 2 < p) (Λ : Circle → Submodule ℝ E)
    (L : Set E) (a : boundaryMapSet hp L) (g : ℂ × E → E) (hg : ContDiff ℝ 2 g)
    (hzero : ∀ z ∈ closedBall (0 : ℂ) 1, g (z, 0) = 0)
    (hnorm : ∀ z ∈ closedBall (0 : ℂ) 1,
      HasFDerivAt (fun v ↦ g (z, v)) (ContinuousLinearMap.id ℝ E) 0)
    (hboundary : ∀ (w : Circle) (v : E),
      g (w, v) ∈ Λ w ↔ representativeL hp a.1 (circleInclusion w) + v ∈ L) :
    ∃ e : OpenPartialHomeomorph (boundaryModel hp Λ) (boundaryMapSet hp L),
      0 ∈ e.source ∧ e 0 = a ∧
      ContDiffOn ℝ 1 (fun ξ ↦ (e ξ).1) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).1) (boundaryModel hp Λ).subtypeL 0 := by
  let W : Type := DiscW1p E (p : ℝ≥0∞)
  let f : W → W := fun u ↦ discCompose hp g hg (u - a.1)
  have hC : ContDiff ℝ 1 f :=
    (contDiff_discCompose hp g hg).comp (contDiff_id.sub contDiff_const)
  have hf₀ : f a.1 = 0 := by
    simpa only [f, sub_self] using discCompose_zero hp g hg hzero
  have hD : HasFDerivAt f (ContinuousLinearMap.id ℝ W) a.1 := by
    have hN : HasFDerivAt (discCompose hp g hg) (ContinuousLinearMap.id ℝ W)
        ((fun u : W ↦ u - a.1) a.1) := by
      simpa only [sub_self] using hasFDerivAt_discCompose_zero hp g hg hnorm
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
        representativeL_discCompose hp g hg (u - a.1) (circleInclusion w)
    rw [hr, hboundary]
    simp only [add_sub_cancel]
  let hs := hC.contDiffAt.hasStrictFDerivAt hD one_ne_zero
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
  have hI : ContDiffAt ℝ 1 e₀.symm 0 := by
    apply e₀.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ W) ht₀
    · rw [he₀, hinv₀]
      exact hD
    · rw [he₀, hinv₀]
      exact hC.contDiffAt (x := a.1)
  have hID : HasFDerivAt e₀.symm (ContinuousLinearMap.id ℝ W) 0 := by
    have h := (hs.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ W)).hasFDerivAt
    change HasFDerivAt e₀.symm (ContinuousLinearMap.id ℝ W) (f a.1) at h
    rwa [hf₀] at h
  obtain ⟨U, hU, hIU⟩ := hI.contDiffOn (m := (1 : ℕ∞ω)) le_rfl (by simp)
  obtain ⟨V, hVU, hV, hV₀⟩ := _root_.mem_nhds_iff.1 hU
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
    have hCin : ContDiffOn ℝ 1 (fun ξ : boundaryModel hp Λ ↦ e₀.symm ξ.1) e.source :=
      (hIU.mono hVU).comp (boundaryModel hp Λ).subtypeL.contDiff.contDiffOn hmap
    apply hCin.congr
    intro ξ hξ
    exact heval ξ hξ
  · have h := hID.comp 0 (boundaryModel hp Λ).subtypeL.hasFDerivAt
    apply h.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds he₀] with ξ hξ
    exact heval ξ hξ

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A smooth defining map and a smooth family of right inverses along the boundary give
a normalized Sobolev chart of its zero-set boundary condition. The right inverse need
only be a right inverse on the boundary; it can be arbitrary in the interior of the disc. -/
theorem exists_boundaryChart_of_definingMap (hp : 2 < p) (m : E → G)
    (hm : ContDiff ℝ ∞ m) (b : ℂ → E) (hb : ContDiff ℝ 2 b)
    (a : boundaryMapSet hp {x | m x = 0})
    (ha : ∀ z : closedBall (0 : ℂ) 1, representativeL hp a.1 z = b z)
    (R : ℂ → G →L[ℝ] E) (hR : ContDiff ℝ 2 R)
    (hRI : ∀ w : Circle,
      (fderiv ℝ m (b w)).comp (R w) = ContinuousLinearMap.id ℝ G) :
    ∃ e : OpenPartialHomeomorph
        (boundaryModel hp (fun w ↦ (fderiv ℝ m (b w)).ker))
        (boundaryMapSet hp {x | m x = 0}),
      0 ∈ e.source ∧ e 0 = a ∧
      ContDiffOn ℝ 1 (fun ξ ↦ (e ξ).1) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).1)
        (boundaryModel hp (fun w ↦ (fderiv ℝ m (b w)).ker)).subtypeL 0 := by
  let g : ℂ × E → E := fun x ↦ x.2 + R x.1
    (m (b x.1 + x.2) - m (b x.1) - fderiv ℝ m (b x.1) x.2)
  have hg : ContDiff ℝ 2 g := by
    have hb₂ : ContDiff ℝ 2 (fun x : ℂ × E ↦ b x.1) :=
      (hb.of_le (by simp)).comp contDiff_fst
    have hm₂ : ContDiff ℝ 2 m := hm.of_le (by simp)
    have hDm : ContDiff ℝ 2 (fun x : ℂ × E ↦ fderiv ℝ m (b x.1)) :=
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
  apply exists_boundaryChart_of_flattening hp _ _ a g hg hzero hnorm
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

end JainFirst.DiscSobolev
