module

public import JainFirst.Topology.CompactPathArcsLocal
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Endpoint arcs in an original compact path

This is the original compact-path contract on an arbitrary real interval.
The target has its original topology and only needs Hausdorffness and real
local coordinates along the image of the supplied path. The extracted arc
retains both endpoint values and lies in that same original image.
-/

public noncomputable section

open Function Set
open scoped unitInterval

namespace JainFirst.Topology.CompactPathArcs

set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Extract an endpoint arc from a continuous path on any nondegenerate
closed real interval. Local real charts are required only along its image. -/
theorem exists_injective_path_Icc {a b : ℝ} (hab : a < b)
    (h : Icc a b → X) (hh : Continuous h)
    (hne : h ⟨a, ⟨le_rfl, hab.le⟩⟩ ≠ h ⟨b, ⟨hab.le, le_rfl⟩⟩)
    (hcharts : ∀ z ∈ range h, ∃ e : OpenPartialHomeomorph X ℝ, z ∈ e.source) :
    ∃ p : Path (h ⟨a, ⟨le_rfl, hab.le⟩⟩) (h ⟨b, ⟨hab.le, le_rfl⟩⟩),
      Injective p ∧ range p ⊆ range h := by
  let e := iccHomeoI a b hab
  have hleft : e.symm (0 : unitInterval) = ⟨a, ⟨le_rfl, hab.le⟩⟩ := by
    apply Subtype.ext
    simp [e]
  have hright : e.symm (1 : unitInterval) = ⟨b, ⟨hab.le, le_rfl⟩⟩ := by
    apply Subtype.ext
    simp [e]
  let q : Path (h ⟨a, ⟨le_rfl, hab.le⟩⟩) (h ⟨b, ⟨hab.le, le_rfl⟩⟩) :=
    { toFun := h ∘ e.symm
      continuous_toFun := hh.comp e.symm.continuous
      source' := by simp [hleft]
      target' := by simp [hright] }
  have hqrange : range q ⊆ range h := by
    rintro z ⟨t, rfl⟩
    exact ⟨e.symm t, rfl⟩
  obtain ⟨p, hp, hprange⟩ := exists_injective_path_in_range q hne
    (fun z hz ↦ hcharts z (hqrange hz))
  exact ⟨p, hp, hprange.trans hqrange⟩

/-- The explicit continuous-map version of the compact-path action. The
new parameter is the unit interval; no equality with the full old image
or monotone/continuous readback into the old parameter is asserted. -/
theorem exists_continuous_injective_arc_Icc {a b : ℝ} (hab : a < b)
    (h : Icc a b → X) (hh : Continuous h)
    (hne : h ⟨a, ⟨le_rfl, hab.le⟩⟩ ≠ h ⟨b, ⟨hab.le, le_rfl⟩⟩)
    (hcharts : ∀ z ∈ range h, ∃ e : OpenPartialHomeomorph X ℝ, z ∈ e.source) :
    ∃ α : unitInterval → X, Continuous α ∧ Injective α ∧
      α 0 = h ⟨a, ⟨le_rfl, hab.le⟩⟩ ∧
      α 1 = h ⟨b, ⟨hab.le, le_rfl⟩⟩ ∧ range α ⊆ range h := by
  obtain ⟨p, hp, hprange⟩ := exists_injective_path_Icc hab h hh hne hcharts
  exact ⟨p, p.continuous, hp, p.source, p.target, hprange⟩

/-- An equivalent adapter for an ambient real map continuous on `[a,b]`. -/
theorem exists_injective_path_of_continuousOn {a b : ℝ} (hab : a < b)
    (h : ℝ → X) (hh : ContinuousOn h (Icc a b)) (hne : h a ≠ h b)
    (hcharts : ∀ z ∈ h '' Icc a b, ∃ e : OpenPartialHomeomorph X ℝ, z ∈ e.source) :
    ∃ p : Path (h a) (h b), Injective p ∧ range p ⊆ h '' Icc a b := by
  let h' : Icc a b → X := fun t ↦ h t
  have hh' : Continuous h' := hh.comp_continuous continuous_subtype_val (fun t ↦ t.property)
  have hrange : range h' ⊆ h '' Icc a b := by
    rintro z ⟨t, rfl⟩
    exact ⟨t, t.property, rfl⟩
  obtain ⟨p, hp, hprange⟩ := exists_injective_path_Icc hab h' hh' hne
    (fun z hz ↦ hcharts z (hrange hz))
  exact ⟨p, hp, hprange.trans hrange⟩

/-- The compact-path theorem in the existing native local-real format:
an open neighbourhood carries an open embedding into the real line.
The open partial chart is constructed from that same neighbourhood, so
the adapter adds no chart-selection or nonemptiness hypothesis. -/
theorem exists_continuous_injective_arc_Icc_of_locallyReal {a b : ℝ} (hab : a < b)
    (h : Icc a b → X) (hh : Continuous h)
    (hne : h ⟨a, ⟨le_rfl, hab.le⟩⟩ ≠ h ⟨b, ⟨hab.le, le_rfl⟩⟩)
    (hloc : ∀ v : X, ∃ W : Set X, IsOpen W ∧ v ∈ W ∧
      ∃ φ : W → ℝ, Topology.IsOpenEmbedding φ) :
    ∃ α : unitInterval → X, Continuous α ∧ Injective α ∧
      α 0 = h ⟨a, ⟨le_rfl, hab.le⟩⟩ ∧
      α 1 = h ⟨b, ⟨hab.le, le_rfl⟩⟩ ∧ range α ⊆ range h := by
  apply exists_continuous_injective_arc_Icc hab h hh hne
  intro z _
  obtain ⟨W, hW, hzW, φ, hφ⟩ := hloc z
  letI : Nonempty W := ⟨⟨z, hzW⟩⟩
  let eW : OpenPartialHomeomorph W X :=
    hW.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : W → X)
  let eφ : OpenPartialHomeomorph W ℝ := hφ.toOpenPartialHomeomorph φ
  refine ⟨eW.symm.trans eφ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  constructor
  · simpa only [eW, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] using
      (show z ∈ range (Subtype.val : W → X) from ⟨⟨z, hzW⟩, rfl⟩)
  · simp only [eφ, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
      Set.preimage_univ, Set.mem_univ]

end JainFirst.Topology.CompactPathArcs
