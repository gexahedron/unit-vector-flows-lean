module

public import JainFirst.Pairwise.NativeCylindricalEndsSpectral
public import JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Sobolev

/-!
# A common spectral weight for the retained cylindrical end family

The family of original end equations is an input throughout. Actual endpoint
nondegeneracy and finiteness of those same full chord carriers produce their
spectral realizations and one positive admissible weight. In particular, the
aligned-reference corollary keeps the height parameter that was already
selected; this file never invokes a height selector.

The weight and spectral records belong to the original compact end equations.
Their transport to the reindexed noncompact cylindrical operator, Fredholm
realization, regularity and continuation remain separate statements.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

/-- Choose one positive spectral weight for a supplied family of original
end data. The datum at every index, its complete chord paths and both actual
branes are unchanged. No height parameter or equation is selected here. -/
theorem nativeTraceEnds_uniform_spectralWeight_of_retainedFamily_endpoints {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
    (P : Finset E × Bool → StripData σ)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints
        (I₀ := (B₀).model) (I₁ := nativeStageModel i.1)
        (P i) (B₀).embedding (nativeTraceEndStageParam hR hsmall e i))
    (hFinite : ∀ i, Finite (nativeTraceEndFamilyChord G hR hsmall e (P i) i)) :
    ∃ δ > 0, ∃ gap : ∀ i : Finset E × Bool,
        nativeTraceEndFamilyChord G hR hsmall e (P i) i → ℝ,
      ∀ i g, NativeInterface.AdmissibleWeight δ (gap i g) ∧
        EndSpectralRealization (P i) B₀ (nativeTraceEndStageBrane hR hsmall e i)
          (chordFlow (P i) 0) g (gap i g) := by
  classical
  have hnd (i : Finset E × Bool) : NondegeneratePair
      (I₀ := (B₀).model) (I₁ := (nativeTraceEndStageBrane hR hsmall e i).model)
      (P i) (hσ).isNondegenerate (B₀).embedding
      (nativeTraceEndStageBrane hR hsmall e i).embedding (chordFlow (P i) 0) :=
    nondegeneratePair_chordFlow (P i) (hσ).isNondegenerate
      (B₀).embedding (nativeTraceEndStageBrane hR hsmall e i).embedding
      (graphLagrangianObligation G φ Floer.V2.Label.vertex)
      (nativeTraceEndStageParam_isLagrangianEmbedding hR hsmall e i)
      (mixedStage_complementary_dimensions G φ i.1).symm (hEnd i)
  have hSpectral (i : Finset E × Bool)
      (g : nativeTraceEndFamilyChord G hR hsmall e (P i) i) :
      ∃ gap, EndSpectralRealization (P i) B₀ (nativeTraceEndStageBrane hR hsmall e i)
        (chordFlow (P i) 0) g gap :=
    exists_endSpectralRealization_chordFlow (P i) (hσ).isNondegenerate B₀
      (nativeTraceEndStageBrane hR hsmall e i)
      (graphBranes_support G φ Floer.V2.Label.vertex)
      (nativeTraceEndStageBrane_support hR hsmall e i) (hnd i) g
  choose gap hReal using hSpectral
  have hPos (i : Finset E × Bool)
      (g : nativeTraceEndFamilyChord G hR hsmall e (P i) i) : 0 < gap i g := by
    obtain ⟨-,_,_,_,_,-,-,-,-,h⟩ := hReal i g
    exact h.1
  let Chords := Σ i : Finset E × Bool,
    nativeTraceEndFamilyChord G hR hsmall e (P i) i
  let : ∀ i : Finset E × Bool,
      Finite (nativeTraceEndFamilyChord G hR hsmall e (P i) i) := hFinite
  let : ∀ i : Finset E × Bool,
      Fintype (nativeTraceEndFamilyChord G hR hsmall e (P i) i) :=
    fun _ ↦ Fintype.ofFinite _
  let : Fintype Chords := inferInstance
  let gaps (g : Chords) : ℝ := gap g.1 g.2
  by_cases h : (Finset.univ : Finset Chords).Nonempty
  · let m := Finset.univ.inf' h gaps
    have hm : 0 < m := (Finset.lt_inf'_iff h).2 fun q _ ↦ hPos q.1 q.2
    refine ⟨m / 2, half_pos hm, gap, fun i g ↦ ⟨⟨half_pos hm, ?_⟩, hReal i g⟩⟩
    exact (half_lt_self hm).trans_le
      (Finset.inf'_le gaps (Finset.mem_univ (⟨i, g⟩ : Chords)))
  · refine ⟨1, by norm_num, gap, fun i g ↦ ?_⟩
    exact (h ⟨⟨i, g⟩, Finset.mem_univ _⟩).elim

/-- Specialize to the already retained reference family and height. In
particular, the output contains only a weight and gaps, never another `a`. -/
theorem nativeTraceEnds_uniform_spectralWeight_of_retainedReferences {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
    (reference : Finset E × Bool → StripData σ) (a : D → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints
        (I₀ := (B₀).model) (I₁ := nativeStageModel i.1)
        (sphereHeightStripData (reference i) a) (B₀).embedding
        (nativeTraceEndStageParam hR hsmall e i))
    (hFinite : ∀ i, Finite (nativeTraceEndFamilyChord G hR hsmall e
      (sphereHeightStripData (reference i) a) i)) :
    ∃ δ > 0, ∃ gap : ∀ i : Finset E × Bool,
        nativeTraceEndFamilyChord G hR hsmall e
          (sphereHeightStripData (reference i) a) i → ℝ,
      ∀ i g, NativeInterface.AdmissibleWeight δ (gap i g) ∧
        EndSpectralRealization (sphereHeightStripData (reference i) a) B₀
          (nativeTraceEndStageBrane hR hsmall e i)
          (chordFlow (sphereHeightStripData (reference i) a) 0) g (gap i g) := by
  exact nativeTraceEnds_uniform_spectralWeight_of_retainedFamily_endpoints
    G φ hR hsmall e (fun i ↦ sphereHeightStripData (reference i) a) hEnd hFinite

/-- The exact aligned-reference application keeps its original lower
structure, prescribed upper structures and already selected common height. -/
theorem nativeCylindricalEnds_retainedAlignedReferences_spectralWeight {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
    {J₀ : SmoothAlmostComplexStructure Iₛ (D → UnitSphere)} (h₀ : (σ).Compatible J₀)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ (D → UnitSphere))
    (hUpper : ∀ i, (σ).Compatible (upper i)) (a : D → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints
        (I₀ := (B₀).model) (I₁ := nativeStageModel i.1)
        (sphereHeightStripData (nativeCylindricalAlignedReferences h₀ upper hUpper i) a)
        (B₀).embedding (nativeTraceEndStageParam hR hsmall e i))
    (hFinite : ∀ i, Finite (nativeTraceEndFamilyChord G hR hsmall e
      (sphereHeightStripData (nativeCylindricalAlignedReferences h₀ upper hUpper i) a) i)) :
    ∃ δ > 0, ∃ gap : ∀ i : Finset E × Bool,
        nativeTraceEndFamilyChord G hR hsmall e
          (sphereHeightStripData (nativeCylindricalAlignedReferences h₀ upper hUpper i) a) i → ℝ,
      ∀ i g, NativeInterface.AdmissibleWeight δ (gap i g) ∧
        EndSpectralRealization
          (sphereHeightStripData (nativeCylindricalAlignedReferences h₀ upper hUpper i) a) B₀
          (nativeTraceEndStageBrane hR hsmall e i)
          (chordFlow
            (sphereHeightStripData (nativeCylindricalAlignedReferences h₀ upper hUpper i) a) 0)
          g (gap i g) := by
  exact nativeTraceEnds_uniform_spectralWeight_of_retainedReferences
    G φ hR hsmall e (nativeCylindricalAlignedReferences h₀ upper hUpper) a hEnd hFinite

end JainFirst.Pairwise
