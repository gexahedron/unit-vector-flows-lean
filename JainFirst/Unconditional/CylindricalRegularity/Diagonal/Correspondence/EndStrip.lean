module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.Fibre
public import JainFirst.Pairwise.NativeCylindricalGraphStrips
public import JainFirst.Pairwise.HamiltonianImageStripCarriers
import all JainFirst.Pairwise.HamiltonianImageStripData

/-!
# Package MC, end side (agent `dmc`)

A strip `v` of the compact final frame `compactData edge (chordFinalFrameData P)` of an end equation `P`,
between the compact moved vertex brane `range (movedLowerEmbedding G φ edge P₀)` of a datum `P₀` with the same
time-one map and the compact end brane `range (compactEndEmbedding … i)`, is the compact final-frame image of a
strip `w` of `P` between the vertex brane and the end stage brane of `i`:

  `v (s, t) = coordinates (φ^P_{t→1} (w (s, t)))`,

and `w` is nonstationary when `v` is. Construction: `NativeCylindricalGraph.fullStrip` (assemble the selected-edge
coordinates) and `chordPhysicalFrameStrip` (final frame → physical frame), with the chords identified by
`chordFinalFrameChordEquiv`. No analytic statement is involved.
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
  JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local instance endStripVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance endStripSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance endStripRestManifold {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "hσF" => sphereProductForm_isSymplectic (Dart E)

/-- The compact moved vertex brane of `P₀` is the compact final lower set of any datum with the same time-one map. -/
theorem range_movedLowerEmbedding_eq (P P₀ : StripData (sphereProductForm (Dart E)))
    (hflow : chordFlow P 0 1 = chordFlow P₀ 0 1) :
    range (movedLowerEmbedding G φ edge P₀) =
      compactSupport edge (chordFinalLower P G.vertexConstraint) := by
  rw [movedLowerEmbedding_coe, movedLowerParam_range]
  change compactSupport edge (chordFlow P₀ 0 1 '' G.vertexConstraint) =
    compactSupport edge (chordFlow P 0 1 '' G.vertexConstraint)
  rw [hflow]

/-- **The end side of package MC.** Every strip of the compact final frame of `P` between the compact moved vertex
brane and the compact end brane of `i` is the compact final-frame image of a strip of `P` between the vertex brane and
the end stage brane of `i`; nonstationarity is preserved. -/
theorem exists_endStrip (P P₀ : StripData (sphereProductForm (Dart E))) (i : Finset E × Bool)
    (hflow : chordFlow P 0 1 = chordFlow P₀ 0 1)
    {x y : HamiltonianChord (compactData edge (chordFinalFrameData P hσF))
      (range (movedLowerEmbedding G φ edge P₀))
      (range (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) i))}
    (v : Strip (compactData edge (chordFinalFrameData P hσF)) x y) :
    ∃ (x₁ y₁ : EndChord G edge hR P i) (w : Strip P x₁ y₁),
      (v.Nonstationary → w.Nonstationary) ∧
        ∀ q, v.map q = coordinates edge (chordFlow P q.2.val 1 (w.map q)) := by
  have hL₀ := (range_movedLowerEmbedding_eq G φ edge P P₀ hflow).subset
  have hL₁ : range (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) i) ⊆
      compactSupport edge (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) := by
    rw [compactEndEmbedding_coe, compactEndParam_range]
  have hP' : ∀ t z, (chordFinalFrameData P hσF).hamiltonian (t, z) = 0 := fun _ _ ↦ rfl
  obtain ⟨x₁, hx⟩ : ∃ x₁ : EndChord G edge hR P i, chordFinalFrameChord P hσF x₁ =
      fullChord edge (chordFinalFrameData P hσF) hP' _ _ (chordMono hL₀ hL₁ x) :=
    ⟨(chordFinalFrameChordEquiv P hσF).symm _, by
      rw [← chordFinalFrameChordEquiv_apply, Equiv.apply_symm_apply]⟩
  obtain ⟨y₁, hy⟩ : ∃ y₁ : EndChord G edge hR P i, chordFinalFrameChord P hσF y₁ =
      fullChord edge (chordFinalFrameData P hσF) hP' _ _ (chordMono hL₀ hL₁ y) :=
    ⟨(chordFinalFrameChordEquiv P hσF).symm _, by
      rw [← chordFinalFrameChordEquiv_apply, Equiv.apply_symm_apply]⟩
  let w : Strip P x₁ y₁ := chordPhysicalFrameStrip hσF (stripCongr hx.symm hy.symm
    (fullStrip edge (chordFinalFrameData P hσF) hP' _ _ (stripMono hL₀ hL₁ v)))
  have hw : ∀ q, w.map q = chordFlow P 1 q.2.val (assemble edge (v.map q)) := fun _ ↦ rfl
  have hvw : ∀ q, v.map q = coordinates edge (chordFlow P q.2.val 1 (w.map q)) := by
    intro q
    rw [hw, chordFlow_trans P (sphereProductForm_isSymplectic (Dart E)).isNondegenerate, chordFlow_self,
      coordinates_assemble]
  refine ⟨x₁, y₁, w, ?_, hvw⟩
  rintro ⟨s, s', t, h⟩
  refine ⟨s, s', t, fun he ↦ h ?_⟩
  rw [hvw (stripParameter s, t), hvw (stripParameter s', t), he]

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence
