module

public import Mathlib.Topology.Homeomorph.Lemmas

/-! The exact weighted carrier of an actual phase slice. A continuous
actual lift identifying the unchanged physical maps transports the
native open slice to the same weighted zero and the same quotient. -/

public noncomputable section

open Function Set Topology

namespace JainFirst.Pairwise

set_option autoImplicit false

/-- Only weighted section zeros whose unchanged map is an actual member of
the chosen native neighbourhood enter this linear phase-zero carrier. -/
def mixedStageCobordismRelativePhaseWeightedCarrier
    {X N M Y R : Type*} [Zero Y] [Zero R] (window : Set X) (V : Set N)
    (sec : X → Y) (slice : X → R) (physical : X → M) (readMap : N → M) : Set X :=
  {b | b ∈ window ∧ sec b = 0 ∧ slice b = 0 ∧ ∃ v ∈ V, physical b = readMap v}

/-- The genuine phase-zero representatives and the actual weighted
carrier identify the same open quotient neighbourhood. The homeomorphism
sends an actual represented state to the original quotient point. -/
theorem exists_mixedStageCobordismRelativePhaseWeightedSliceHomeomorph
    {X N M Q Y R : Type*} [TopologicalSpace X] [TopologicalSpace N] [TopologicalSpace M]
    [TopologicalSpace Q] [Zero Y] [Zero R]
    (window : Set X) (V : Set N) (sec : X → Y) (slice : X → R)
    (physical : X → M) (readMap : N → M) (phase : M → R) (q : N → Q)
    (v₀ : N) (hv₀ : v₀ ∈ V) (hp₀ : phase (readMap v₀) = 0)
    (hPhysical : ContinuousOn physical window)
    (hMap : IsEmbedding readMap)
    (hPhase : ∀ b ∈ window, phase (physical b) = slice b)
    (read : V → X) (hRead : Continuous read)
    (hReadSpec : ∀ v : V, read v ∈ window ∧ physical (read v) = readMap v.val ∧ sec (read v) = 0 ∧
      ∀ b ∈ window, physical b = readMap v.val → sec b = 0 → read v = b)
    (hQuot : IsOpenEmbedding (fun v : ↥(V ∩ {v | phase (readMap v) = 0}) ↦ q v.val)) :
    let B := mixedStageCobordismRelativePhaseWeightedCarrier window V sec slice physical readMap
    ∃ (U : Set Q), IsOpen U ∧ q v₀ ∈ U ∧
      ∃ H : B ≃ₜ U, ∀ (b : B) (v : N), v ∈ V → physical b.val = readMap v →
        (H b).val = q v := by
  let B := mixedStageCobordismRelativePhaseWeightedCarrier window V sec slice physical readMap
  let S := V ∩ {v | phase (readMap v) = 0}
  let toV (v : S) : V := ⟨v.val,v.property.1⟩
  let lift (v : S) : B := by
    refine ⟨read (toV v),?_⟩
    obtain ⟨hw,hm,hz,_⟩ := hReadSpec (toV v)
    have hsl : slice (read (toV v)) = 0 :=
      (hPhase _ hw).symm.trans ((congrArg phase hm).trans v.property.2)
    exact ⟨hw,hz,hsl,v.val,v.property.1,hm⟩
  have hLift : Continuous lift :=
    (hRead.comp (continuous_subtype_val.subtype_mk (fun v : S ↦ v.property.1))).subtype_mk
      (fun v : S ↦ (lift v).property)
  have hComp : (fun b : B ↦ physical b.val) ∘ lift = readMap ∘ (Subtype.val : S → N) := by
    funext v
    exact (hReadSpec (toV v)).2.1
  have hBmap : Continuous (fun b : B ↦ physical b.val) :=
    hPhysical.comp_continuous continuous_subtype_val (fun b : B ↦ b.property.1)
  have hLiftEmbed : IsEmbedding lift := IsEmbedding.of_comp hLift hBmap
    (hComp.symm ▸ hMap.comp IsEmbedding.subtypeVal)
  have hChoose (b : B) (v : N) (hv : v ∈ V) (hm : physical b.val = readMap v) :
      ∃ w : S, w.val = v ∧ lift w = b := by
    have hPhaseV : phase (readMap v) = 0 :=
      (congrArg phase hm).symm.trans ((hPhase b.val b.property.1).trans b.property.2.2.1)
    let w : S := ⟨v,hv,hPhaseV⟩
    exact ⟨w,rfl,Subtype.ext ((hReadSpec (toV w)).2.2.2 b.val b.property.1 hm b.property.2.1)⟩
  have hSurj : Surjective lift := by
    intro b
    obtain ⟨v,hv,hm⟩ := b.property.2.2.2
    obtain ⟨w,_,hw⟩ := hChoose b v hv hm
    exact ⟨w,hw⟩
  let L : S ≃ₜ B := hLiftEmbed.toHomeomorphOfSurjective hSurj
  let qS (v : S) := q v.val
  let U := range qS
  have hU : IsOpen U := hQuot.isOpen_range
  have hvU : q v₀ ∈ U := ⟨⟨v₀,hv₀,hp₀⟩,rfl⟩
  let Q₀ : S ≃ₜ U := hQuot.isEmbedding.toHomeomorph
  let H : B ≃ₜ U := L.symm.trans Q₀
  refine ⟨U,hU,hvU,H,?_⟩
  intro b v hv hm
  obtain ⟨w,hw,hLw⟩ := hChoose b v hv hm
  have he : L.symm b = w := by
    apply L.injective
    rw [L.apply_symm_apply]
    exact hLw.symm
  change qS (L.symm b) = q v
  rw [he]
  exact congrArg q hw

end JainFirst.Pairwise
