module

public import JainFirst.Pairwise.GraphNativeCount
public import JainFirst.Pairwise.TrineHeightChords
public import JainFirst.Pairwise.NativeLabelEquiv
public import JainFirst.Pairwise.TrineReindexedEnergy
import all JainFirst.Pairwise.TrineReindexedModuli
import all JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Pairwise.GraphNativeCount
import all JainFirst.Unconditional.PSS.NaryInactiveCount

/-!
# Energy of a nonzero entry of the split graph differential

The same local datum supplies both the support of the weighted count
and the energy on the four ordered crossing fibres. An inactive sector
cannot split up the moving fibre. The proof uses the actual endpoint
weight comparison on each whole sector, including sectors with zero sum.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold Classical

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.SplitProduct NativeTorusWeights TrineReindex TrineAmbient Unconditional.PSS

set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {V E K : Type} [Fintype V] [Fintype E] [Field K]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (D : StripData trineProductForm) (ε : ℝ)
    (hD : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (P : StripData (sphereProductForm (Dart E)))
    (hH : ∀ t x, P.hamiltonian (t,x) =
      0 + ∑ v, (piData D).hamiltonian (t,blockRestrict (vertexDartEquiv G φ) v x))
    (hJ : ∀ (t : ℝ) (x : Dart E → UnitSphere)
      (w : TangentSpace (sphereProductModel (Dart E)) x) (v : V) (i : Fin 3),
      P.complexStructure.tangentEndomorphism (t,x) w (vertexDartEquiv G φ ⟨v,i⟩) =
        (piData D).complexStructure.tangentEndomorphism
          (t,blockRestrict (vertexDartEquiv G φ) v x)
          (fun j ↦ w (vertexDartEquiv G φ ⟨v,j⟩)) i)

local notation "ι" => vertexDartEquiv G φ
local notation "A" => fun _ : V ↦ piData D
local notation "L" => mem_vertexConstraint_iff G φ
local notation "T" => mem_base_torus G φ
local notation "cr" => chordRestrict ι A P hH L T
local notation "LocalChord" => HamiltonianChord D (nativeLabels false) (nativeLabels true)
local notation "GlobalChord" => HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))
local notation "ch" o:max b:max =>
  (nativeLabelChordEquiv (D := D) (prescribedHeightChord D ε hD o b) : LocalChord)


/-- The selected finite endpoint sum in native trine coordinates. -/
def crossingEntry (rigid : ∀ (a b : HamiltonianChord D (nativeLabels false)
    (nativeLabels true)), Fintype (IsolatedStrip a b)) (character : Fin 3 → Kˣ) (a b : LocalChord) : K :=
  letI : Fintype (IsolatedStrip a b) := rigid a b
  ∑ q : IsolatedStrip a b, (nativeModuliWeight character q.val : K)

include hH hJ in
/-- The nonzero entry is in the actual finite matrix at the base stage.
The local hypotheses are exactly the support assertion and the energy
field of the chosen whole fibres. All weights use the same graph character. -/
theorem nativeBaseCounts_nonzero_energy (hε : 0 < ε) (hπ : ε < Real.pi)
    (rigid : ∀ (a b : HamiltonianChord D (nativeLabels false) (nativeLabels true)),
      Fintype (IsolatedStrip a b))
    (f : E → Kˣ)
    (hshape : ∀ (v : V) (j i : Bool × Bool), j ≠ (!i.1, i.2) →
      crossingEntry D rigid (fun k ↦ (f (φ v k).val.1)⁻¹) (ch i.1 i.2) (ch j.1 j.2) = 0)
    (henergy : ∀ (o b : Bool) (q : IsolatedStrip (ch o b) (ch (!o) b)),
      q.val.energy = Real.pi)
    (x y : GlobalChord) [Fintype (IsolatedStrip x y)]
    (hne : (∑ q : IsolatedStrip x y, (stageModuliWeight G φ f q.val : K)) ≠ 0) :
    ∃ q : IsolatedStrip x y, q.val.energy = Real.pi := by
  let e := (prescribedHeightChordEquiv D ε hD hε hπ).trans nativeLabelChordEquiv
  have vanish (v : V) (a b : LocalChord)
      (h : ∀ q : IsolatedStrip a b, q.val.energy ≠ Real.pi) :
      crossingEntry D rigid (fun k ↦ (f (φ v k).val.1)⁻¹) a b = 0 := by
    obtain ⟨i, rfl⟩ := e.surjective a
    obtain ⟨j, rfl⟩ := e.surjective b
    by_cases he : j = (!i.1, i.2)
    · subst j
      unfold crossingEntry
      apply Finset.sum_eq_zero
      intro q _
      exact (h q (henergy i.1 i.2 q)).elim
    · exact hshape v j i he
  by_contra hn
  apply hne
  let ht (v : V) : Fintype (IsolatedStrip (tupleChord D (cr v x)) (tupleChord D (cr v y))) :=
    rigid _ _
  let hp (v : V) : Fintype (IsolatedStrip (cr v x) (cr v y)) :=
    Fintype.ofEquiv _ (isolatedStripHomeomorph D).symm.toEquiv
  apply sum_isolatedStrip_zero_of_inactive_sums ι A P hH hJ L T
    (fun q ↦ (stageModuliWeight G φ f q.val : K))
  intro v h ho
  change (∑ q : IsolatedStrip (cr v x) (cr v y),
    (stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q.val) : K)) = 0
  apply stageModuliWeight_insert_sum_zero G φ (fun _ ↦ D) P hH hJ v h f
  have hz := vanish v (tupleChord D (cr v x)) (tupleChord D (cr v y)) (by
    intro q hq
    obtain ⟨p, rfl⟩ := (isolatedStripHomeomorph D).surjective q
    apply hn
    refine ⟨insertIsolatedOfInactive ι A P hH hJ L T v h ho p, ?_⟩
    rw [insertIsolatedOfInactive_energy]
    exact (moduliHomeomorph_energy D p.val).symm.trans hq)
  unfold crossingEntry at hz
  simpa only [isolatedStripHomeomorph, Homeomorph.subtype_toEquiv,
    Equiv.subtypeEquiv_apply, Homeomorph.coe_toEquiv] using
      ((isolatedStripHomeomorph D).toEquiv.sum_comp
        (fun q ↦ (nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q.val : K))).trans hz

end JainFirst.Pairwise.GraphCoefficients
