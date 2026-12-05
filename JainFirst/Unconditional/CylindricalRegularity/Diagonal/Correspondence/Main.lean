module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.EndStrip
public import JainFirst.Unconditional.CylindricalEndData.FirstLemmas

/-!
# Package MC (`EndsCorrespondence`): closing theorems (agent `dmc`)

* `endsCorrespondence_of_flow` — **general form**: for any parameterized end data `ends` and any admissible families
  `Fam p s` over the generic constructor `endsSharedData a (ends p) s`, if every `ends p i` has the time-one map of the
  seed `P a (∅, false)` (the moved vertex identity of `EndsCorrespondence` says exactly this on the vertex brane, so the
  hypothesis cannot be dropped), then `EndsCorrespondence … a ends Fam`.
* `endsCorrespondence_of_hamiltonian` — the same with the hypothesis in the shape the end family supplies
  (`(ends p i).hamiltonian = (P a i).hamiltonian`, `EndFamily.sameHamiltonian`): the height flow does not depend on
  the reference (`nativeTraceEnds_heightFlow_reference_eq`), and the flow only on the Hamiltonian
  (`chordFlow_eq_of_hamiltonian`).
* `seedCorrespondence : SeedCorrespondence …` and `memberCorrespondence : MemberCorrespondence …` — the frozen seed and
  member forms, with no further hypothesis.

Proof of the general form: cylinder side `exists_fibre_correspondence` (`Correspondence/Fibre.lean`), the compact lower
set `compactSupport (originalMovedLower a) = range (movedLowerEmbedding (P a (∅,false)))`, end side `exists_endStrip`
(`Correspondence/EndStrip.lean`), and the moved vertex identity from `movedLowerParam` and the flow hypothesis.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local instance mainVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance mainSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance mainRestManifold {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "P" => originalHeightData hRef upper hUpper
local notation "W'" => bufferedWindow W

/-- The compact lower set of the cylinder (`L₀ a profile` of `Interfaces.lean`) is the range of the compact moved
vertex embedding of the seed `P a (∅, false)`. -/
theorem compactSupport_originalMovedLower (a : Dart E → Vec3) :
    compactSupport edge (originalMovedLower G hRef upper hUpper a) =
      range (movedLowerEmbedding G φ edge (P a (∅, false))) :=
  (range_movedLowerEmbedding_eq G φ edge (P a (∅, false)) (P a (∅, false)) rfl).symm

/-- **Package MC, general form.** For any parameterized end data whose time-one maps are that of the seed
`P a (∅, false)`, and any admissible families over the generic constructor, every diagonal strip of every member
corresponds to a compact final-frame strip and to a nonstationary strip of the end equation, with the brane, product
and moved-vertex identities of `EndsCorrespondence`. -/
theorem endsCorrespondence_of_flow (a : Dart E → Vec3) {Λ : Type}
    (ends : Λ → Finset E × Bool → StripData (sphereProductForm (Dart E)))
    (Fam : ∀ (p : Λ) (s : Finset E),
      Family RD W' (endsSharedData edge hRef upper hUpper a (ends p) s (R * horizontalTraceRotation.im)))
    (hFlow : ∀ (p : Λ) (i : Finset E × Bool),
      chordFlow (ends p i) 0 1 = chordFlow (P a (∅, false)) 0 1) :
    EndsCorrespondence G φ edge hRef upper hUpper hR W a ends Fam := by
  intro p s b profile _hprofile hprof input output u hu
  obtain ⟨k, y₀, m, hm, hneg, hslope, Z, hZ, hcZ, hSplit, hUp, x, y, v, huv, hv⟩ :=
    exists_fibre_correspondence edge hR W' (actualCompactLower_compatible edge hRef upper hUpper a)
      (endsCompactData edge (ends p) s) (Fam p s) (fun _ _ _ ↦ rfl) s b hprof
      (compactSupport edge (originalMovedLower G hRef upper hUpper a)) u hu
  have hL := (compactSupport_originalMovedLower G φ edge hRef upper hUpper a).subset
  obtain ⟨x₁, y₁, w, hw, hvw⟩ := exists_endStrip G φ edge hR (ends p (endIndex edge s k))
    (P a (∅, false)) (endIndex edge s k) (hFlow p _) (stripMono hL subset_rfl v)
  refine ⟨k, y₀, m, hm, hneg, hslope, Z, hZ, hcZ, hSplit, hUp, _, _, stripMono hL subset_rfl v, huv,
    x₁, y₁, w, hw hv, fun n ↦ ?_, hvw⟩
  have h₁ := movedLowerEmbedding_apply G φ edge (P a (∅, false)) n
  have h₂ : movedLowerParam G φ edge (P a (∅, false)) n =
      coordinates edge (chordFlow (P a (∅, false)) 0 1 (vertexBraneParam G φ n)) := rfl
  rw [h₁, h₂, hFlow p]

/-- **Package MC, general form with the end-family hypothesis** (`EndFamily.sameHamiltonian` shape). -/
theorem endsCorrespondence_of_hamiltonian (a : Dart E → Vec3) {Λ : Type}
    (ends : Λ → Finset E × Bool → StripData (sphereProductForm (Dart E)))
    (Fam : ∀ (p : Λ) (s : Finset E),
      Family RD W' (endsSharedData edge hRef upper hUpper a (ends p) s (R * horizontalTraceRotation.im)))
    (hH : ∀ (p : Λ) (i : Finset E × Bool), (ends p i).hamiltonian = (P a i).hamiltonian) :
    EndsCorrespondence G φ edge hRef upper hUpper hR W a ends Fam := by
  refine endsCorrespondence_of_flow G φ edge hRef upper hUpper hR W a ends Fam fun p i ↦ ?_
  rw [chordFlow_eq_of_hamiltonian (hH p i)]
  funext z
  exact nativeTraceEnds_heightFlow_reference_eq (originalReference hRef upper hUpper i)
    (originalReference hRef upper hUpper (∅, false)) a 0 1 z

/-- **Package MC at the Cayley seed** (the frozen `SeedCorrespondence`, no further hypothesis). -/
theorem seedCorrespondence : SeedCorrespondence G φ edge hRef upper hUpper hR W :=
  fun a Fam ↦ endsCorrespondence_of_hamiltonian G φ edge hRef upper hUpper hR W a
    (fun _ ↦ P a) (fun _ s ↦ Fam s) fun _ _ ↦ rfl

/-- **Package MC for the members of the end family** (the frozen `MemberCorrespondence`, no further hypothesis; only
`EndFamily.sameHamiltonian` is used). -/
theorem memberCorrespondence : MemberCorrespondence G φ edge hRef upper hUpper hR W :=
  fun a _U Q _hQ Fam ↦ endsCorrespondence_of_hamiltonian G φ edge hRef upper hUpper hR W a Q.data Fam
    Q.sameHamiltonian

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence
