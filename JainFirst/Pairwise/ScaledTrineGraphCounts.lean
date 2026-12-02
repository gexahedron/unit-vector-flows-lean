module

public import JainFirst.Pairwise.GraphFilteredZero
public import JainFirst.Pairwise.TrineFilteredNativeCounts
public import Mathlib.Algebra.Order.Field.Pi

/-! The constructed trine counts give complete actual graph counts within a
common linear energy window. The common scale is chosen for the finite
vertex set, and all product, label, energy, and coefficient comparisons are
the previously proved native maps. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold Classical

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.SplitProduct NativeTorusWeights TrineReindex TrineAmbient
  Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (D : V → StripData trineProductForm)
  (hHlocal : ∀ v t p, (D v).hamiltonian (t,p) = globalHamiltonian 1 p)
  {K : V → Set TrineProduct} (hK : ∀ v, IsClosed (K v))
  (hinter : ∀ v, globalTrine ∩ globalEquators ⊆ interior (K v))
  (hJlocal : ∀ v, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K v, ∀ w : TangentSpace I₃ p,
    (D v).complexStructure.tangentEndomorphism (t,p) w = globalStructure p w)
  (P : ℝ → StripData (sphereProductForm (Dart E))) {c : ℝ → ℝ}
  (hH : ∀ ε t x, (P ε).hamiltonian (t,x) =
    c ε + ∑ v, (piData ((D v).scaleHamiltonian ε)).hamiltonian
      (t,blockRestrict (vertexDartEquiv G φ) v x))
  (hJ : ∀ ε (t : ℝ) (x : Dart E → UnitSphere)
    (w : TangentSpace (sphereProductModel (Dart E)) x) (v : V) (i : Fin 3),
    (P ε).complexStructure.tangentEndomorphism (t,x) w (vertexDartEquiv G φ ⟨v,i⟩) =
      (piData ((D v).scaleHamiltonian ε)).complexStructure.tangentEndomorphism
        (t,blockRestrict (vertexDartEquiv G φ) v x)
        (fun j ↦ w (vertexDartEquiv G φ ⟨v,j⟩)) i)

local notation "LocalChord" ε:max v:max => HamiltonianChord (StripData.scaleHamiltonian (D v) ε)
  (nativeLabels false) (nativeLabels true)
local notation "GlobalChord" ε:max => HamiltonianChord (P ε)
  G.vertexConstraint (edgeStage (∅ : Finset E))

include hHlocal hK hinter hJlocal hH hJ in
/-- For a finite split trine graph, every actual isolated native graph fibre
in the linear energy window is finite and its complete coefficient sum is
zero in characteristic two. No unfiltered finiteness or index premise is used. -/
theorem exists_scaledTrine_graph_filtered_counts {F : Type} [Field F] [CharP F 2]
    (f : E → Fˣ) (C : ℝ) (hC : 2 ≤ C) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ x y : GlobalChord ε,
      Finite (FilteredIsolatedStrip (C * ε) x y) ∧
      ∀ (fin : Fintype (FilteredIsolatedStrip (C * ε) x y)),
        let := fin
        (∑ q : FilteredIsolatedStrip (C * ε) x y,
          (stageModuliWeight G φ f q.val.val : F)) = 0 := by
  classical
  choose δ hδ hcount using fun v ↦
    exists_scaledTrine_filtered_native_counts (fun i ↦ (f (φ v i).val.1)⁻¹)
      (D v) (hHlocal v) (hK v) (hinter v) (hJlocal v) C hC
  obtain ⟨η, hη, hηδ⟩ :=
    Pi.exists_forall_pos_add_lt (x := fun _ : V ↦ (0 : ℝ)) hδ
  refine ⟨η, hη, ?_⟩
  intro ε hε x y
  have hlocal (v : V) :=
    hcount v ε ⟨hε.1, hε.2.trans (by simpa only [zero_add] using hηδ v)⟩
  let : ∀ v (a b : LocalChord ε v), Finite (FilteredIsolatedStrip (C * ε) a b) :=
    fun v a b ↦ (hlocal v a b).1
  let : ∀ v (a b : LocalChord ε v), Fintype (FilteredIsolatedStrip (C * ε) a b) :=
    fun _ _ _ ↦ Fintype.ofFinite _
  refine ⟨finite_nativeBase_filtered G φ (fun v ↦ (D v).scaleHamiltonian ε)
    (P ε) (hH ε) (hJ ε) (C * ε) x y, ?_⟩
  intro fin
  let := fin
  apply nativeBase_filtered_sum_zero G φ (fun v ↦ (D v).scaleHamiltonian ε)
    (P ε) (hH ε) (hJ ε) (C * ε) x y f
  intro v a b
  exact (hlocal v a b).2 inferInstance

include hHlocal hK hinter hJlocal in
/-- The canonical actual graph energy-window matrix can be constructed at
every sufficiently small scale, and every entry is zero. -/
theorem exists_scaledTrine_graph_filtered_matrix_zero {F : Type} [Field F] [CharP F 2]
    (f : E → Fˣ) (C : ℝ) (hC : 2 ≤ C) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∃ rigid : ∀ v (a b : LocalChord ε v), Fintype (FilteredIsolatedStrip (C * ε) a b),
        nativeBaseFilteredMatrix G φ (fun v ↦ (D v).scaleHamiltonian ε)
          (P ε) (hH ε) (hJ ε) (C * ε) rigid f = 0 := by
  classical
  choose δ hδ hcount using fun v ↦
    exists_scaledTrine_filtered_native_counts (fun i ↦ (f (φ v i).val.1)⁻¹)
      (D v) (hHlocal v) (hK v) (hinter v) (hJlocal v) C hC
  obtain ⟨η, hη, hηδ⟩ :=
    Pi.exists_forall_pos_add_lt (x := fun _ : V ↦ (0 : ℝ)) hδ
  refine ⟨η, hη, ?_⟩
  intro ε hε
  have hlocal (v : V) :=
    hcount v ε ⟨hε.1, hε.2.trans (by simpa only [zero_add] using hηδ v)⟩
  let : ∀ v (a b : LocalChord ε v), Finite (FilteredIsolatedStrip (C * ε) a b) :=
    fun v a b ↦ (hlocal v a b).1
  let rigid : ∀ v (a b : LocalChord ε v), Fintype (FilteredIsolatedStrip (C * ε) a b) :=
    fun _ _ _ ↦ Fintype.ofFinite _
  refine ⟨rigid, ?_⟩
  apply nativeBaseFilteredMatrix_zero G φ (fun v ↦ (D v).scaleHamiltonian ε)
    (P ε) (hH ε) (hJ ε) (C * ε) f
  intro v a b
  exact (hlocal v a b).2 inferInstance

end JainFirst.Pairwise.GraphCoefficients
