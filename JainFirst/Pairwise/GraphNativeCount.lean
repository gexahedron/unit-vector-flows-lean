module

public import JainFirst.Pairwise.GraphNativeInsertion
public import JainFirst.Unconditional.PSS.NaryInactiveCount

/-! The canonical base-stage count is constructed from finite native trine
carriers. Its vanishing follows from the actual local character sums, without
stationary-isolation, insertion-map, or coefficient-comparison hypotheses. -/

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

include hH in
/-- Finiteness of the actual local chord sets gives the actual global finite carrier. -/
theorem finite_nativeBase_chords [∀ v, Finite (LocalChord v)] : Finite GlobalChord := by
  classical
  let e := (blockChordEquiv ι A P hH L T).trans
    (Equiv.piCongrRight fun v ↦ chordEquiv (D v))
  exact Finite.of_equiv (∀ v, LocalChord v) e.symm

include hH in
/-- One actual chord in each local factor gives an actual base-stage chord. -/
theorem nonempty_nativeBase_chords (hn : ∀ v, Nonempty (LocalChord v)) :
    Nonempty GlobalChord := by
  classical
  let e := (blockChordEquiv ι A P hH L T).trans
    (Equiv.piCongrRight fun v ↦ chordEquiv (D v))
  exact ⟨e.symm (fun v ↦ Classical.choice (hn v))⟩

include hH hJ in
/-- The actual isolated base-stage fibres are finite whenever their native
trine counterparts are finite. No stationary-isolation theorem is needed. -/
theorem finite_nativeBase_isolated
    [∀ v (a b : LocalChord v), Finite (IsolatedStrip a b)] (x y : GlobalChord) :
    Finite (IsolatedStrip x y) := by
  classical
  apply finite_isolatedStrip_of_blocks_no_stationary ι A P hH hJ L T
  intro v a b
  exact (finite_isolatedStrip_iff (D v)).2 inferInstance

/-- Construct the base-stage count on genuine chords and isolated strips,
with the common geometric graph exponent. -/
def nativeBaseCounts (chords : ∀ v, Fintype (LocalChord v))
    (rigid : ∀ v (a b : LocalChord v), Fintype (IsolatedStrip a b)) : StageCounts G ∅ where
  datum := P
  chords := by
    letI := chords
    letI : ∀ v, Finite (LocalChord v) := fun v ↦ inferInstance
    exact @Fintype.ofFinite GlobalChord (finite_nativeBase_chords G φ D P hH)
  rigid x y := by
    letI := rigid
    letI : ∀ v (a b : LocalChord v), Finite (IsolatedStrip a b) :=
      fun v a b ↦ inferInstance
    exact @Fintype.ofFinite (IsolatedStrip x y)
      (finite_nativeBase_isolated G φ D P hH hJ x y)
  exponent := stageIsolatedExponent G φ

variable [chords : ∀ v : V,
      Fintype (HamiltonianChord (D v) (nativeLabels false) (nativeLabels true))]
    [rigid : ∀ (v : V)
      (a b : HamiltonianChord (D v) (nativeLabels false) (nativeLabels true)),
      Fintype (IsolatedStrip a b)]

/-- Vanishing of the complete actual native local character sums forces the
canonical base matrix to vanish. All product and coefficient transport is proved. -/
theorem nativeBaseCounts_matrix_zero (f : E → Kˣ)
    (hz : ∀ (v : V) (a b : LocalChord v),
      ∑ q : IsolatedStrip a b,
        (nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q.val : K) = 0) :
    (nativeBaseCounts G φ D P hH hJ chords rigid).matrix f = 0 := by
  classical
  ext y x
  change (∑ q : IsolatedStrip x y, (stageModuliWeight G φ f q.val : K)) = 0
  let : ∀ v, Fintype (IsolatedStrip (cr v x) (cr v y)) := fun v ↦
    Fintype.ofEquiv _ (isolatedStripHomeomorph (D v)).symm.toEquiv
  apply sum_isolatedStrip_zero_of_inactive_sums ι A P hH hJ L T
    (fun q ↦ (stageModuliWeight G φ f q.val : K))
  intro v h _ho
  change (∑ q : IsolatedStrip (cr v x) (cr v y),
    (stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q.val) : K)) = 0
  apply stageModuliWeight_insert_sum_zero G φ D P hH hJ v h f
  simpa only [isolatedStripHomeomorph, Homeomorph.subtype_toEquiv,
    Equiv.subtypeEquiv_apply, Homeomorph.coe_toEquiv] using ((isolatedStripHomeomorph (D v)).toEquiv.sum_comp
    (fun q ↦ (nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q.val : K))).trans
      (hz v _ _)

end JainFirst.Pairwise.GraphCoefficients
