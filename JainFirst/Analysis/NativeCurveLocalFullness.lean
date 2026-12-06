module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Local fullness of a continuous injective curve in real coordinates

On a sufficiently small closed real interval, a continuous injective real
function is strictly monotone or strictly antitone. The intermediate value
theorem therefore makes the image of its interior a neighbourhood of every
interior image point. Applying a supplied real coordinate on the target gives
the same statement in the target's original topology.

The target needs only a real open partial homeomorphism at the point in
question. No manifold structure, smoothness, nonzero derivative, or separate
openness/fullness assumption is used. The open-domain corollary applies
directly to a neck ray while excluding its endpoint.
-/

public noncomputable section

open Filter Function Set Topology

namespace JainFirst.Analysis.NativeCurveLocalFullness

set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

/-- A continuous map that is injective near a real parameter sends every
neighbourhood of that parameter to a neighbourhood in the original target
topology, provided its image point has a real open coordinate. -/
theorem image_mem_nhds_of_realCoordinate
    {f : ℝ → X} {U : Set ℝ} {x : ℝ}
    (hU : U ∈ 𝓝 x) (hf : ContinuousOn f U) (hinj : InjOn f U)
    (e : OpenPartialHomeomorph X ℝ) (he : f x ∈ e.source)
    {V : Set ℝ} (hV : V ∈ 𝓝 x) :
    f '' V ∈ 𝓝 (f x) := by
  have hSource : f ⁻¹' e.source ∈ 𝓝 x :=
    (hf.continuousAt hU).preimage_mem_nhds (e.open_source.mem_nhds he)
  obtain ⟨a, b, hxab, hIcc, hSub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (inter_mem hU (inter_mem hV hSource))
  have hxab' : x ∈ Ioo a b := by
    simpa only [interior_Icc] using
      (mem_interior_iff_mem_nhds.2 hIcc : x ∈ interior (Icc a b))
  have hab : a ≤ b := hxab.1.trans hxab.2
  let k : ℝ → ℝ := e ∘ f
  have hk : ContinuousOn k (Icc a b) :=
    e.continuousOn.comp (hf.mono (fun t ht ↦ (hSub ht).1))
      (fun t ht ↦ (hSub ht).2.2)
  have hki : InjOn k (Icc a b) := by
    intro s hs t ht hst
    exact hinj (hSub hs).1 (hSub ht).1
      (e.injOn (hSub hs).2.2 (hSub ht).2.2 hst)
  have hImage : k '' Ioo a b ∈ 𝓝 (k x) := by
    rcases hk.strictMonoOn_of_injOn_Icc' hab hki with hm | hm
    · rw [hk.image_Ioo_of_strictMonoOn hab hm]
      exact isOpen_Ioo.mem_nhds
        ⟨hm (left_mem_Icc.2 hab) hxab hxab'.1,
          hm hxab (right_mem_Icc.2 hab) hxab'.2⟩
    · rw [hk.image_Ioo_of_strictAntiOn hab hm]
      exact isOpen_Ioo.mem_nhds
        ⟨hm hxab (right_mem_Icc.2 hab) hxab'.2,
          hm (left_mem_Icc.2 hab) hxab hxab'.1⟩
  have hNative := e.symm.image_mem_nhds (e.map_source he) hImage
  change e.symm '' (k '' Ioo a b) ∈ 𝓝 (e.symm (e (f x))) at hNative
  rw [e.left_inv he] at hNative
  apply mem_of_superset hNative
  rintro y ⟨z, ⟨t, ht, rfl⟩, rfl⟩
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  exact ⟨t, (hSub ht').2.1, (e.left_inv (hSub ht').2.2).symm⟩

/-- The same local fullness statement for a map defined only on an open
subset of the real line. In particular, the domain may be an open neck ray
with the exact native recovery selected only on that ray. -/
theorem subtype_image_mem_nhds_of_realCoordinate
    {U : Set ℝ} (hU : IsOpen U) {f : U → X}
    (hf : Continuous f) (hinj : Injective f)
    (x : U) (e : OpenPartialHomeomorph X ℝ) (he : f x ∈ e.source)
    {V : Set U} (hV : V ∈ 𝓝 x) :
    f '' V ∈ 𝓝 (f x) := by
  classical
  let g : ℝ → X := fun t ↦ if ht : t ∈ U then f ⟨t, ht⟩ else f x
  have hg (t : ℝ) (ht : t ∈ U) : g t = f ⟨t, ht⟩ := dite_eq_left ht
  have hgc : ContinuousOn g U := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact hf.congr (fun t ↦ (hg t t.property).symm)
  have hgi : InjOn g U := by
    intro s hs t ht hst
    rw [hg s hs, hg t ht] at hst
    exact congrArg Subtype.val (hinj hst)
  have hImage : g '' ((Subtype.val : U → ℝ) '' V) ∈ 𝓝 (g x) :=
    image_mem_nhds_of_realCoordinate (hU.mem_nhds x.property) hgc hgi e
      (by simpa only [hg x x.property] using he)
      (hU.isOpenMap_subtype_val.image_mem_nhds hV)
  have hgx : g (x : ℝ) = f x := hg x x.property
  rw [hgx] at hImage
  apply mem_of_superset hImage
  rintro y ⟨t, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z, hz, (hg z z.property).symm⟩

/-- A continuous injective curve in a space with real coordinates at all
its image points is an open map. Each coordinate is used only locally. -/
theorem isOpenMap_of_realCoordinates
    {U : Set ℝ} (hU : IsOpen U) {f : U → X}
    (hf : Continuous f) (hinj : Injective f)
    (hChart : ∀ x : U, ∃ e : OpenPartialHomeomorph X ℝ, f x ∈ e.source) :
    IsOpenMap f := by
  intro V hV
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he⟩ := hChart x
  exact subtype_image_mem_nhds_of_realCoordinate hU hf hinj x e he (hV.mem_nhds hx)

/-- The original curve is a homeomorphism onto its open image; this is a
consequence of continuity, injectivity, and the real coordinate theorem. -/
theorem isOpenEmbedding_of_realCoordinates
    {U : Set ℝ} (hU : IsOpen U) {f : U → X}
    (hf : Continuous f) (hinj : Injective f)
    (hChart : ∀ x : U, ∃ e : OpenPartialHomeomorph X ℝ, f x ∈ e.source) :
    IsOpenEmbedding f :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap hf hinj
    (isOpenMap_of_realCoordinates hU hf hinj hChart)

end JainFirst.Analysis.NativeCurveLocalFullness
