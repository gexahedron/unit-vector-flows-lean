module

public import JainFirst.Pairwise.GraphNativeInsertion
public import JainFirst.Pairwise.TrineReindexedEnergy

/-! Finite energy-window counts on the actual native graph strip quotient.
The product decomposition and the graph-to-local coefficient ratio are
applied within the window; unfiltered finiteness is not required. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold Classical

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.SplitProduct NativeTorusWeights TrineReindex Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (D : V → StripData trineProductForm)
    (P : StripData (sphereProductForm (Dart E))) {c : ℝ}
    (hH : ∀ t x, P.hamiltonian (t,x) =
      c + ∑ v, (piData (D v)).hamiltonian (t,blockRestrict (vertexDartEquiv G φ) v x))
    (hJ : ∀ (t : ℝ) (x : Dart E → UnitSphere)
      (w : TangentSpace (sphereProductModel (Dart E)) x) (v : V) (i : Fin 3),
      P.complexStructure.tangentEndomorphism (t,x) w (vertexDartEquiv G φ ⟨v,i⟩) =
        (piData (D v)).complexStructure.tangentEndomorphism
          (t,blockRestrict (vertexDartEquiv G φ) v x)
          (fun j ↦ w (vertexDartEquiv G φ ⟨v,j⟩)) i)

local notation "ι" => vertexDartEquiv G φ
local notation "A" => fun v ↦ piData (D v)
local notation "L" => mem_vertexConstraint_iff G φ
local notation "T" => mem_base_torus G φ
local notation "cr" => chordRestrict ι A P hH L T
local notation "LocalChord" v => HamiltonianChord (D v) (nativeLabels false) (nativeLabels true)
local notation "GlobalChord" => HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))

variable {F : Type} [Field F]

include hH hJ in
/-- Native trine finiteness is needed only within the chosen energy window
to obtain finiteness of the actual isolated graph fibre in that window. -/
theorem finite_nativeBase_filtered (B : ℝ)
    [∀ v (a b : LocalChord v), Finite (FilteredIsolatedStrip B a b)]
    (x y : GlobalChord) : Finite (FilteredIsolatedStrip B x y) := by
  classical
  apply finite_filteredIsolatedStrip_of_blocks ι A P hH hJ L T B
  intro v
  exact (finite_filteredIsolatedStrip_iff (D v) B).2 inferInstance

section Insertion

variable {x y : HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))}
  (v : V)
  (h : ∀ w, w ≠ v →
    chordRestrict (vertexDartEquiv G φ) (fun v ↦ piData (D v)) P hH
      (mem_vertexConstraint_iff G φ) (mem_base_torus G φ) w x =
    chordRestrict (vertexDartEquiv G φ) (fun v ↦ piData (D v)) P hH
      (mem_vertexConstraint_iff G φ) (mem_base_torus G φ) w y)

/-- The fixed graph-to-local coefficient ratio preserves a vanishing sum
over the complete local fibre within an arbitrary energy window. -/
theorem stageModuliWeight_insert_filtered_sum_zero (B : ℝ)
    [Fintype (FilteredIsolatedStrip B (cr v x) (cr v y))] (f : E → Fˣ)
    (hz : ∑ q : FilteredIsolatedStrip B (cr v x) (cr v y),
      (nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹)
        (moduliHomeomorph (D v) q.val.val) : F) = 0) :
    ∑ q : FilteredIsolatedStrip B (cr v x) (cr v y),
      (stageModuliWeight G φ f
        (insertModuli ι A P hH hJ L T v h q.val.val) : F) = 0 := by
  cases isEmpty_or_nonempty (FilteredIsolatedStrip B (cr v x) (cr v y)) with
  | inl he =>
    let := he
    exact Finset.sum_eq_zero fun q _ ↦ isEmptyElim q
  | inr hn =>
    let q₀ : FilteredIsolatedStrip B (cr v x) (cr v y) := Classical.choice hn
    let ratio := stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q₀.val.val) /
      nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) (moduliHomeomorph (D v) q₀.val.val)
    have hc (q : FilteredIsolatedStrip B (cr v x) (cr v y)) :
        stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q.val.val) =
          ratio * nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹)
            (moduliHomeomorph (D v) q.val.val) :=
      (div_eq_iff_eq_mul).mp
        (stageModuliWeight_insert_ratio G φ D P hH hJ v h f q.val.val q₀.val.val)
    simp_rw [hc, Units.val_mul]
    rw [← Finset.mul_sum, hz, mul_zero]

end Insertion

include hH hJ in
/-- Local energy-window cancellation gives the actual graph coefficient sum
in the same window. No unrestricted local fibre or regularity premise occurs. -/
theorem nativeBase_filtered_sum_zero (B : ℝ)
    [∀ v (a b : LocalChord v), Fintype (FilteredIsolatedStrip B a b)]
    (x y : GlobalChord) [Fintype (FilteredIsolatedStrip B x y)] (f : E → Fˣ)
    (hz : ∀ (v : V) (a b : LocalChord v),
      ∑ q : FilteredIsolatedStrip B a b,
        (nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q.val.val : F) = 0) :
    ∑ q : FilteredIsolatedStrip B x y,
      (stageModuliWeight G φ f q.val.val : F) = 0 := by
  classical
  let : ∀ v, Fintype (FilteredIsolatedStrip B (cr v x) (cr v y)) := fun v ↦
    Fintype.ofEquiv _ (filteredIsolatedStripHomeomorph (D v) B).symm.toEquiv
  apply sum_filteredIsolatedStrip_zero_of_inactive_sums ι A P hH hJ L T B
    (fun q ↦ (stageModuliWeight G φ f q.val.val : F))
  intro v h _ho
  change (∑ q : FilteredIsolatedStrip B (cr v x) (cr v y),
    (stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q.val.val) : F)) = 0
  apply stageModuliWeight_insert_filtered_sum_zero G φ D P hH hJ v h B f
  have hs := (filteredIsolatedStripHomeomorph (D v)
    (x := cr v x) (y := cr v y) B).toEquiv.sum_comp
    (fun q ↦ (nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q.val.val : F))
  simpa only [Homeomorph.coe_toEquiv, filteredIsolatedStripHomeomorph_val] using
    hs.trans (hz v _ _)

/-- The matrix of actual isolated native graph sums in one finite energy
window. This definition makes no assertion about unfiltered Floer counts. -/
def nativeBaseFilteredMatrix (B : ℝ)
    (rigid : ∀ v (a b : LocalChord v), Fintype (FilteredIsolatedStrip B a b))
    (f : E → Fˣ) : Matrix GlobalChord GlobalChord F := fun y x ↦ by
  letI := rigid
  letI : ∀ v (a b : LocalChord v), Finite (FilteredIsolatedStrip B a b) :=
    fun v a b ↦ inferInstance
  letI : Fintype (FilteredIsolatedStrip B x y) :=
    @Fintype.ofFinite _ (finite_nativeBase_filtered G φ D P hH hJ B x y)
  exact ∑ q : FilteredIsolatedStrip B x y, (stageModuliWeight G φ f q.val.val : F)

/-- All entries of the canonical actual energy-window matrix vanish when
the corresponding complete native trine energy-window sums vanish. -/
theorem nativeBaseFilteredMatrix_zero (B : ℝ)
    [rigid : ∀ v (a b : LocalChord v), Fintype (FilteredIsolatedStrip B a b)]
    (f : E → Fˣ)
    (hz : ∀ (v : V) (a b : LocalChord v),
      ∑ q : FilteredIsolatedStrip B a b,
        (nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q.val.val : F) = 0) :
    nativeBaseFilteredMatrix G φ D P hH hJ B rigid f = 0 := by
  classical
  ext y x
  let : ∀ v (a b : LocalChord v), Finite (FilteredIsolatedStrip B a b) :=
    fun v a b ↦ inferInstance
  let : Fintype (FilteredIsolatedStrip B x y) :=
    @Fintype.ofFinite _ (finite_nativeBase_filtered G φ D P hH hJ B x y)
  apply nativeBase_filtered_sum_zero G φ D P hH hJ B x y f hz

end JainFirst.Pairwise.GraphCoefficients
