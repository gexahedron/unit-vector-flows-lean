module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Bases

/-! Local regularity neighborhoods in a single fixed parameter space
can be combined once their actual solution space is second countable. -/

public noncomputable section

open Filter Set TopologicalSpace Topology

namespace JainFirst.Pairwise

set_option autoImplicit false

variable {X Λ : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [TopologicalSpace Λ] [BaireSpace Λ]

/-- A countable subcover of local regularity neighborhoods gives one dense
(Gδ) set in the very same parameter space. No compactness or uniform
radius for the solution neighborhoods is required. The hypothesis must
hold for every solution in the type supplied as X. -/
theorem exists_cobordismFixedBoundary_denseRegularParameters_of_localCover
    (param : X → Λ) (Regular : X → Prop)
    (hLocal : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ Bad : Set Λ,
      IsClosed Bad ∧ IsNowhereDense Bad ∧ ∀ y ∈ U, param y ∉ Bad → Regular y) :
    ∃ Good : Set Λ, Dense Good ∧ IsGδ Good ∧ ∀ x, param x ∈ Good → Regular x := by
  choose U hU Bad hBadClosed hBadThin hRegular using hLocal
  obtain ⟨I, hI, hCover⟩ := TopologicalSpace.countable_cover_nhds hU
  let G (x : X) := (Bad x)ᶜ
  let Good := ⋂ x ∈ I, G x
  have hOpen (x : X) (_ : x ∈ I) : IsOpen (G x) := (hBadClosed x).isOpen_compl
  have hDense (x : X) (_ : x ∈ I) : Dense (G x) :=
    (isClosed_isNowhereDense_iff_compl.mp ⟨hBadClosed x, hBadThin x⟩).2
  refine ⟨Good, dense_biInter_of_isOpen hOpen hI hDense,
    IsGδ.biInter_of_isOpen hI hOpen, ?_⟩
  intro x hx
  have hX : x ∈ ⋃ y ∈ I, U y := hCover.symm ▸ mem_univ x
  obtain ⟨y, hy, hxU⟩ := mem_iUnion₂.1 hX
  exact hRegular y x hxU (mem_iInter₂.1 hx y hy)

end JainFirst.Pairwise
