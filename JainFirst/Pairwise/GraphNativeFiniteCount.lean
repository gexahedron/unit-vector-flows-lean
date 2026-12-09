module

public import JainFirst.Pairwise.GraphNativeCount
import all JainFirst.Pairwise.GraphNativeCount
public import JainFirst.Pairwise.FiniteStageCountEndpoint
import all JainFirst.Pairwise.FiniteStageCountEndpoint

/-!
# The complete native base count over the chosen coefficient field

The already constructed base carrier and its geometric exponents do not
depend on the coefficient field. Its finite matrix vanishes over any
field when the corresponding entire local native counts vanish.
-/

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

variable [chords : ∀ v : V, Fintype (HamiltonianChord (D v) (nativeLabels false) (nativeLabels true))]
    [rigid : ∀ (v : V) (a b : HamiltonianChord (D v) (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip a b)]
    {𝕜 : Type} [Field 𝕜]


/-- The same actual base datum and entire finite carriers work over any field.
No additional product regularity or stationary-isolation premise is needed. -/
theorem nativeBaseCounts_matrixOver_zero (f : E → 𝕜ˣ)
    (hz : ∀ (v : V) (a b : HamiltonianChord (D v) (nativeLabels false) (nativeLabels true)),
      ∑ q : IsolatedStrip a b,
        (nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q.val : 𝕜) = 0) :
    (nativeBaseCounts G φ D P hH hJ chords rigid).matrixOver f = 0 := by
  classical
  ext y x
  change (∑ q : IsolatedStrip x y, (stageModuliWeight G φ f q.val : 𝕜)) = 0
  let : ∀ v, Fintype (IsolatedStrip (cr v x) (cr v y)) := fun v ↦
    Fintype.ofEquiv _ (isolatedStripHomeomorph (D v)).symm.toEquiv
  apply sum_isolatedStrip_zero_of_inactive_sums ι A P hH hJ L T
    (fun q ↦ (stageModuliWeight G φ f q.val : 𝕜))
  intro v h _ho
  have hLocal := hz v (tupleChord (D v) (cr v x)) (tupleChord (D v) (cr v y))
  change (∑ q : IsolatedStrip (cr v x) (cr v y),
    (stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q.val) : 𝕜)) = 0
  apply stageModuliWeight_insert_sum_zero G φ D P hH hJ v h f
  simpa only [isolatedStripHomeomorph, Homeomorph.subtype_toEquiv,
    Equiv.subtypeEquiv_apply, Homeomorph.coe_toEquiv] using
    ((isolatedStripHomeomorph (D v)).toEquiv.sum_comp
      (fun q ↦ (nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q.val : 𝕜))).trans
        hLocal

end JainFirst.Pairwise.GraphCoefficients
