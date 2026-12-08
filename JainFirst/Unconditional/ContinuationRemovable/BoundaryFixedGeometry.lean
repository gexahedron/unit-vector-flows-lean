module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.FixedPhysicalCentralGradient
public import JainFirst.Unconditional.CrossBlock.Compactness.BoundaryRemoval
public import TauCeti.Geometry.Manifold.TwoForm.Closed
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-! The confined physical graph of a fixed-pair continuation map has a
symplectic neighborhood in which its original endpoint label is a closed
Lagrangian. These data are the inputs to boundary puncture removal. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationRemovable
open Floer ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M Y B H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ B H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem fixed_physical_graph_closed (C : ℝ) (hC : C ≠ 0) (hform : form.IsClosed) :
    ((graphPlaneForm C hC).prod form).IsClosed := by
  have hp : (graphPlaneForm C hC).IsClosed :=
    (SymplecticForm.isSymplectic_constSmooth _).isClosed
  exact SmoothTwoForm.isClosed_prod hp hform

omit [I.Boundaryless] [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] in
theorem fixed_physical_graph_smoothEmbedding {ι : M → Y}
    (hi : IsSmoothEmbedding I 𝓘(ℝ,Y) ∞ ι) :
    IsSmoothEmbedding Ig 𝓘(ℝ,R2 × Y) ∞ (Prod.map (id : R2 → R2) ι) := by
  rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := R2) (F := Y),
    ← chartedSpaceSelf_prod (H := R2) (H' := Y)]
  exact (IsSmoothEmbedding.id (I := Ib) (M := R2)).prodMap hi

omit [I.Boundaryless] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ B] [I'.Boundaryless] in
/-- All the fixed graph geometry, on its actual compact confinement set.
The source segment, range label, and projected compact set are retained. -/
theorem exists_fixed_boundary_graph_geometry
    (hf : form.IsNondegenerate) (hform : form.IsClosed)
    (D : ContinuationData form) {ι : M → Y}
    (hi : IsSmoothEmbedding I 𝓘(ℝ,Y) ∞ ι)
    {j : N → M} (hj : hf.IsLagrangianEmbedding I' j)
    (hclosed : IsClosed (range j)) (t : ℝ)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K) :
    ∃ (C : ℝ) (hC : 0 < C) (U : TopologicalSpace.Opens (R2 × M)) (_hGU : A ×ˢ K ⊆ U),
      let Ω := (graphPlaneForm C hC.ne').prod form
      let ΩU : SmoothTwoForm Ig U :=
        SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
      let JU := restrictGraphStructure (continuationPhysicalGraphACS hf D) U
      let hjG := graphProductLabel_isLagrangian C hC.ne' t hf hj
      let jU := openGraphLabel U hjG.isImmersion.contMDiff.continuous
      ∃ (hΩU : ΩU.IsNondegenerate), ΩU.IsClosed ∧ ΩU.Tames JU ∧
        hΩU.IsLagrangianEmbedding (𝓘(ℝ).prod I') jU ∧ IsClosed (range jU) ∧
        IsCompact (Subtype.val ⁻¹' (A ×ˢ K) : Set U) ∧
        IsSmoothEmbedding Ig 𝓘(ℝ,R2 × Y) ∞
          ((Prod.map (id : R2 → R2) ι) ∘ (Subtype.val : U → R2 × M)) ∧
        (∀ q ∈ U, ∀ a ≠ 0, 0 < Ω.eval₂ q a ((continuationPhysicalGraphACS hf D) q a)) := by
  let J := continuationPhysicalGraphACS hf D
  obtain ⟨C,hC,U,hGU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph
    form J (physicalGraph_horizontal hf D) (physicalGraph_vertical_tame hf D) (hA.prod hK)
  let Ω := (graphPlaneForm C hC.ne').prod form
  let hΩ : Ω.IsNondegenerate := (graphPlane_nondegenerate C hC.ne').prod hf
  let ΩU : SmoothTwoForm Ig U :=
    SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  have hΩU : ΩU.IsNondegenerate := hΩ.mpullback_subtype_val U
  have hcU : ΩU.IsClosed :=
    (fixed_physical_graph_closed C hC.ne' hform).mpullback _ contMDiff_subtype_val
  have hJU : ΩU.Tames (restrictGraphStructure J U) :=
    restrictGraphStructure_tame U (fun _ hp v hv ↦ hTame _ hp v hv)
  have hjG := graphProductLabel_isLagrangian C hC.ne' t hf hj
  have hLag := openGraphLabel_isLagrangian U hΩ hjG
  have hClosed := openGraphLabel_closed U hjG.isImmersion.contMDiff.continuous
    (graphProductLabel_closed t hclosed)
  have hKU : IsCompact (Subtype.val ⁻¹' (A ×ˢ K) : Set U) := by
    apply U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.isCompact_iff.2
    have he : (Subtype.val : U → R2 × M) '' (Subtype.val ⁻¹' (A ×ˢ K) : Set U) =
        A ×ˢ K := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact hq
      · intro hx
        exact ⟨⟨x,hGU hx⟩,hx,rfl⟩
    exact he.symm ▸ (hA.prod hK)
  have hIu := (fixed_physical_graph_smoothEmbedding hi).comp_subtypeVal U
  exact ⟨C,hC,U,hGU,hΩU,hcU,hJU,hLag,hClosed,hKU,hIu,hTame⟩

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.fixed_physical_graph_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.fixed_physical_graph_closed

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.exists_fixed_boundary_graph_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.exists_fixed_boundary_graph_geometry


/-- info: 'JainFirst.Unconditional.ContinuationRemovable.fixed_physical_graph_smoothEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.fixed_physical_graph_smoothEmbedding
