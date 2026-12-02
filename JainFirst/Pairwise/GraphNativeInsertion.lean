module

public import JainFirst.Pairwise.GraphInsertedCoefficients
public import JainFirst.Pairwise.TrineReindexedModuli
public import JainFirst.Pairwise.GraphEndpoint
import all JainFirst.Floer.StripCore
import all JainFirst.Unconditional.PSS.NarySplitIsolated

/-! The actual n-ary insertion has the compactified square used by the
common graph coefficient calculation. -/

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

/-- Native block assembly and the numbered tuple assembly are the same map. -/
theorem blockAssemble_vertex_eq (p : V → (Fin 3 → UnitSphere)) :
    blockAssemble (vertexDartEquiv G φ) p =
      vertexAmbientAssembly G φ (fun v ↦ toTuple (p v)) := by
  funext d
  obtain ⟨⟨v,i⟩, rfl⟩ := (vertexDartEquiv G φ).surjective d
  rw [vertexDartEquiv_apply, vertexAmbientAssembly_numbered]
  have h := congrFun (blockRestrict_assemble (vertexDartEquiv G φ) p v) i
  change blockAssemble (vertexDartEquiv G φ) p (φ v i).val = p v i at h
  rw [h, ← toPi_coordinate, toPi_toTuple]

/-- The two assemblies agree on the entire compactified square. -/
theorem assembleMapC_vertex_eq
    (m : V → C(ChordInterval × ChordInterval, Fin 3 → UnitSphere)) :
    assembleMapC (vertexDartEquiv G φ) m =
      assembledVertexSquare G φ (fun v ↦ toTupleC.comp (m v)) := by
  apply ContinuousMap.ext
  intro q
  exact blockAssemble_vertex_eq G φ (fun v ↦ m v q)

/-- Coordinate regrouping carries the actual stationary strip to its tuple form. -/
theorem tupleStrip_chordStationary (D : StripData trineProductForm)
    (x : HamiltonianChord (piData D) (piLabels false) (piLabels true)) :
    tupleStrip D (chordStationaryStrip (piData D) x) =
      chordStationaryStrip D (tupleChord D x) := by
  rfl

/-- The same identity with two equal chord labels, with their transports explicit. -/
theorem tupleStrip_stationaryStripOfEq (D : StripData trineProductForm)
    {x y : HamiltonianChord (piData D) (piLabels false) (piLabels true)} (h : x = y) :
    tupleStrip D (stationaryStripOfEq h) =
      nativeStationaryBetween (congrArg (tupleChord D) h) := by
  subst y
  exact tupleStrip_chordStationary D x

variable (D : V → StripData trineProductForm)
    (P : StripData (sphereProductForm (Dart E))) {c : ℝ}
    (hH : ∀ t x, P.hamiltonian (t,x) =
      c + ∑ v, (piData (D v)).hamiltonian (t,blockRestrict (vertexDartEquiv G φ) v x))
    (hJ : ∀ (t : ℝ) (x : Dart E → UnitSphere)
      (w : TangentSpace (sphereProductModel (Dart E)) x) (v : V) (i : Fin 3),
      P.complexStructure.tangentEndomorphism (t,x) w (vertexDartEquiv G φ ⟨v,i⟩) =
        (piData (D v)).complexStructure.tangentEndomorphism
          (t,blockRestrict (vertexDartEquiv G φ) v x)
          (fun j ↦ w (vertexDartEquiv G φ ⟨v,j⟩)) i)
    {x y : HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))}

local notation "ι" => vertexDartEquiv G φ
local notation "A" => fun v ↦ piData (D v)
local notation "L" => mem_vertexConstraint_iff G φ
local notation "T" => mem_base_torus G φ
local notation "cr" => chordRestrict ι A P hH L T

/-- Every actual assembled native strip has exactly the tuple assembly map. -/
theorem assembleStrip_vertex_map
    (u : ∀ v, Strip (piData (D v)) (cr v x) (cr v y)) :
    (assembleStrip ι A P hH hJ L T u).map =
      assembledVertexSquare G φ (fun v ↦ (tupleStrip (D v) (u v)).map) := by
  exact assembleMapC_vertex_eq G φ (fun v ↦ (u v).map)

variable (v : V) (h : ∀ w, w ≠ v →
    chordRestrict (vertexDartEquiv G φ) (fun z ↦ piData (D z)) P hH
      (mem_vertexConstraint_iff G φ) (mem_base_torus G φ) w x =
    chordRestrict (vertexDartEquiv G φ) (fun z ↦ piData (D z)) P hH
      (mem_vertexConstraint_iff G φ) (mem_base_torus G φ) w y)

/-- Inactive factors of n-ary insertion become the literal tuple stationary strips. -/
theorem tupleStrip_insertFamily
    (u : Strip (piData (D v)) (cr v x) (cr v y)) (w : V) :
    tupleStrip (D w) (insertFamily ι A P hH L T v h u w) =
      nativeInsertedFamily v (fun z hz ↦ congrArg (tupleChord (D z)) (h z hz))
        (tupleStrip (D v) u) w := by
  by_cases hw : w = v
  · subst w
    rw [insertFamily_self, nativeInsertedFamily_self]
  · rw [insertFamily_ne ι A P hH L T v h u hw,
      nativeInsertedFamily_ne v _ _ hw, tupleStrip_stationaryStripOfEq]

include hJ in
/-- The representative identity required by the common coefficient calculation
holds for the actual n-ary inserted strip, without an extra map-equality premise. -/
theorem insertRep_vertex_map
    (u : {u : Strip (piData (D v)) (cr v x) (cr v y) // u.Nonstationary}) :
    (insertRep ι A P hH hJ L T v h u).val.map =
      assembledVertexSquare G φ (fun w ↦
        (nativeInsertedFamily v (fun z hz ↦ congrArg (tupleChord (D z)) (h z hz))
          (tupleStrip (D v) u.val) w).map) := by
  change (assembleStrip ι A P hH hJ L T (insertFamily ι A P hH L T v h u.val)).map = _
  rw [assembleStrip_vertex_map]
  congr 1
  funext w
  rw [tupleStrip_insertFamily]

variable {K : Type} [Field K]

/-- The actual inserted native strip receives the already constructed common
graph coefficient. The representative identity is now proved. -/
theorem stageStripWeight_insertRep (f : E → Kˣ)
    (u : {u : Strip (piData (D v)) (cr v x) (cr v y) // u.Nonstationary}) :
    stageStripWeight G φ f (insertRep ι A P hH hJ L T v h u).val =
      insertedStripWeight G φ v
        (fun z hz ↦ congrArg (tupleChord (D z)) (h z hz)) f (tupleStrip (D v) u.val) :=
  stageStripWeight_eq_assembled G φ f _ _ (insertRep_vertex_map G φ D P hH hJ v h u)

/-- The representative identity descends to the actual n-ary insertion on
translation quotients. -/
theorem stageModuliWeight_insertModuli (f : E → Kˣ) (q : StripModuli (cr v x) (cr v y)) :
    stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q) =
      insertedModuliWeight G φ v
        (fun z hz ↦ congrArg (tupleChord (D z)) (h z hz)) f (moduliHomeomorph (D v) q) := by
  induction q using Quotient.inductionOn with
  | h u => exact stageStripWeight_insertRep G φ D P hH hJ v h f u

/-- Every actual inserted orbit has the same graph-to-local weight ratio
at fixed endpoints and active vertex. -/
theorem stageModuliWeight_insert_ratio (f : E → Kˣ)
    (q r : StripModuli (cr v x) (cr v y)) :
    stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q) /
        nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) (moduliHomeomorph (D v) q) =
      stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h r) /
        nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) (moduliHomeomorph (D v) r) := by
  rw [stageModuliWeight_insertModuli,stageModuliWeight_insertModuli]
  exact insertedModuliWeight_ratio G φ v _ f _ _

/-- A zero finite local count remains zero on the actual inserted graph
orbits. There is no representative-map or stationary-isolation premise. -/
theorem stageModuliWeight_insert_sum_zero
    [Fintype (IsolatedStrip (cr v x) (cr v y))] (f : E → Kˣ)
    (hz : ∑ q : IsolatedStrip (cr v x) (cr v y),
      (nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹)
        (moduliHomeomorph (D v) q.val) : K) = 0) :
    ∑ q : IsolatedStrip (cr v x) (cr v y),
      (stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q.val) : K) = 0 := by
  cases isEmpty_or_nonempty (IsolatedStrip (cr v x) (cr v y)) with
  | inl he =>
    let := he
    exact Finset.sum_eq_zero fun q _ ↦ isEmptyElim q
  | inr hn =>
    let q₀ : IsolatedStrip (cr v x) (cr v y) := Classical.choice hn
    let ratio := stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q₀.val) /
      nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) (moduliHomeomorph (D v) q₀.val)
    have hc (q : IsolatedStrip (cr v x) (cr v y)) :
        stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q.val) =
          ratio * nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹)
            (moduliHomeomorph (D v) q.val) :=
      (div_eq_iff_eq_mul).mp (stageModuliWeight_insert_ratio G φ D P hH hJ v h f q.val q₀.val)
    simp_rw [hc,Units.val_mul]
    rw [← Finset.mul_sum,hz,mul_zero]

end JainFirst.Pairwise.GraphCoefficients
