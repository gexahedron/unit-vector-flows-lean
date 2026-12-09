module

public import JainFirst.Pairwise.NativeCylindricalEndsLagrangian
public import JainFirst.Pairwise.MixedStageEndWeights
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.MixedStageEndWeights
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Sobolev

/-!
# Actual outgoing nondegenerate pairs and common end spectral weights

The derived outgoing Lagrangian embedding upgrades the verified endpoint
certificate for the same selected height parameter to an actual native
nondegenerate pair. Existing full-chord spectral constructors and a finite
positive minimum give one admissible weight for the entire fixed end family,
including a family of fixed prescribed complex structures. No second height
selection, desired Lagrangian/spectral premise or finite isolated-strip
carrier is used. Nonlinear Fredholmness, regularity and continuation remain
separate.
-/

public noncomputable section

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

/-- Actual original native chords with the same full paths and literal
family upper support, not a separately enumerated intersection carrier. -/
abbrev nativeTraceEndFamilyChord {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (e : E) (P : StripData σ) (i : Finset E × Bool) :=
  HamiltonianChord P G.vertexConstraint (range (nativeTraceEndStageParam hR hsmall e i))

/-- The selected endpoint certificate yields actual V2 nondegeneracy on
DERIVED actual Lagrangian embeddings, without another height choice. -/
theorem nativeTraceEnds_nondegenerate_of_endpoints {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (P : StripData σ)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints
        (I₀ := (B₀).model) (I₁ := nativeStageModel i.1)
        P (B₀).embedding (nativeTraceEndStageParam hR hsmall e i)) :
    ∀ i : Finset E × Bool, NondegeneratePair
      (I₀ := (B₀).model) (I₁ := (nativeTraceEndStageBrane hR hsmall e i).model)
      P (hσ).isNondegenerate (B₀).embedding
      (nativeTraceEndStageBrane hR hsmall e i).embedding (chordFlow P 0) := by
  intro i
  exact nondegeneratePair_chordFlow P (hσ).isNondegenerate
    (B₀).embedding (nativeTraceEndStageBrane hR hsmall e i).embedding
    (graphLagrangianObligation G φ Floer.V2.Label.vertex)
    (nativeTraceEndStageParam_isLagrangianEmbedding hR hsmall e i)
    (mixedStage_complementary_dimensions G φ i.1).symm (hEnd i)

/-- For an already selected actual datum, endpoint nondegeneracy and the
proved finite actual chord carriers give one weight without changing P. -/
theorem nativeTraceEnds_uniform_spectralWeight_of_endpoints {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (P : StripData σ)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints
        (I₀ := (B₀).model) (I₁ := nativeStageModel i.1)
        P (B₀).embedding (nativeTraceEndStageParam hR hsmall e i))
    (hFinite : ∀ i, Finite (nativeTraceEndFamilyChord G hR hsmall e P i)) :
    ∃ δ > 0, ∃ gap : ∀ i : Finset E × Bool, nativeTraceEndFamilyChord G hR hsmall e P i → ℝ,
      ∀ i g, NativeInterface.AdmissibleWeight δ (gap i g) ∧
        EndSpectralRealization P B₀ (nativeTraceEndStageBrane hR hsmall e i)
          (chordFlow P 0) g (gap i g) := by
  classical
  have hnd := nativeTraceEnds_nondegenerate_of_endpoints G φ hR hsmall e P hEnd
  have hSpectral (i : Finset E × Bool) (g : nativeTraceEndFamilyChord G hR hsmall e P i) :
      ∃ gap, EndSpectralRealization P B₀ (nativeTraceEndStageBrane hR hsmall e i)
        (chordFlow P 0) g gap :=
    exists_endSpectralRealization_chordFlow P (hσ).isNondegenerate B₀
      (nativeTraceEndStageBrane hR hsmall e i)
      (graphBranes_support G φ Floer.V2.Label.vertex)
      (nativeTraceEndStageBrane_support hR hsmall e i) (hnd i) g
  choose gap hReal using hSpectral
  have hPos (i : Finset E × Bool) (g : nativeTraceEndFamilyChord G hR hsmall e P i) :
      0 < gap i g := by
    obtain ⟨-,_,_,_,_,-,-,-,-,h⟩ := hReal i g
    exact h.1
  let Chords := Σ i : Finset E × Bool, nativeTraceEndFamilyChord G hR hsmall e P i
  let : ∀ i : Finset E × Bool, Finite (nativeTraceEndFamilyChord G hR hsmall e P i) := hFinite
  let : ∀ i : Finset E × Bool, Fintype (nativeTraceEndFamilyChord G hR hsmall e P i) :=
    fun _ ↦ Fintype.ofFinite _
  let : Fintype Chords := inferInstance
  let gaps (g : Chords) : ℝ := gap g.1 g.2
  by_cases h : (Finset.univ : Finset Chords).Nonempty
  · let m := Finset.univ.inf' h gaps
    have hm : 0 < m := (Finset.lt_inf'_iff h).2 fun q _ ↦ hPos q.1 q.2
    refine ⟨m/2,half_pos hm,gap,fun i g ↦ ⟨⟨half_pos hm,?_⟩,hReal i g⟩⟩
    exact (half_lt_self hm).trans_le
      (Finset.inf'_le gaps (Finset.mem_univ (⟨i,g⟩ : Chords)))
  · refine ⟨1,by norm_num,gap,fun i g ↦ ?_⟩
    exact (h ⟨⟨i,g⟩,Finset.mem_univ _⟩).elim

/-- Select the actual height ONCE using the already verified enlarged-family
selector, then construct the true outgoing Lagrangian/nondegenerate/spectral
package at that SAME a. No desired embedding or spectral premise is input. -/
theorem exists_nativeTraceEnds_uniform_spectralWeight {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (reference : StripData σ) :
    ∃ a : D → Vec3, let P := sphereHeightStripData reference a
      (∀ i : Finset E × Bool, NondegeneratePair
        (I₀ := (B₀).model) (I₁ := (nativeTraceEndStageBrane hR hsmall e i).model)
        P (hσ).isNondegenerate (B₀).embedding
        (nativeTraceEndStageBrane hR hsmall e i).embedding (chordFlow P 0)) ∧
      (∀ i, Finite (nativeTraceEndFamilyChord G hR hsmall e P i)) ∧
      ∃ δ > 0, ∃ gap : ∀ i : Finset E × Bool, nativeTraceEndFamilyChord G hR hsmall e P i → ℝ,
        ∀ i g, NativeInterface.AdmissibleWeight δ (gap i g) ∧
          EndSpectralRealization P B₀ (nativeTraceEndStageBrane hR hsmall e i)
            (chordFlow P 0) g (gap i g) := by
  obtain ⟨a,_,hEnd,hFinite⟩ :=
    exists_nativeTraceEnds_simultaneous_finite_chords G φ hR hsmall e reference
  refine ⟨a,?_,hFinite,?_⟩
  · exact nativeTraceEnds_nondegenerate_of_endpoints G φ hR hsmall e
      (sphereHeightStripData reference a) hEnd
  · exact nativeTraceEnds_uniform_spectralWeight_of_endpoints G φ hR hsmall e
      (sphereHeightStripData reference a) hEnd hFinite

/-- The same construction preserves an entire fixed family of prescribed
complex structures. The ONE height parameter and full flows are shared;
the distinct nonlinear J-equations are retained, not identified. -/
theorem exists_nativeTraceEnds_uniform_spectralWeight_prescribedReferences {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
    (reference : Finset E × Bool → StripData σ) :
    ∃ a : D → Vec3, let P := fun i ↦ sphereHeightStripData (reference i) a
      (∀ i : Finset E × Bool, NondegeneratePair
        (I₀ := (B₀).model) (I₁ := (nativeTraceEndStageBrane hR hsmall e i).model)
        (P i) (hσ).isNondegenerate (B₀).embedding
        (nativeTraceEndStageBrane hR hsmall e i).embedding (chordFlow (P i) 0)) ∧
      (∀ i, Finite (nativeTraceEndFamilyChord G hR hsmall e (P i) i)) ∧
      ∃ δ > 0, ∃ gap : ∀ i : Finset E × Bool,
          nativeTraceEndFamilyChord G hR hsmall e (P i) i → ℝ,
        ∀ i g, NativeInterface.AdmissibleWeight δ (gap i g) ∧
          EndSpectralRealization (P i) B₀ (nativeTraceEndStageBrane hR hsmall e i)
            (chordFlow (P i) 0) g (gap i g) := by
  classical
  obtain ⟨a,_,_,hEnd,hFinite⟩ :=
    exists_nativeTraceEnds_simultaneous_finite_chords_prescribedReferences G φ hR hsmall e reference
  let P := fun i ↦ sphereHeightStripData (reference i) a
  have hnd (i : Finset E × Bool) : NondegeneratePair
      (I₀ := (B₀).model) (I₁ := (nativeTraceEndStageBrane hR hsmall e i).model)
      (P i) (hσ).isNondegenerate (B₀).embedding
      (nativeTraceEndStageBrane hR hsmall e i).embedding (chordFlow (P i) 0) :=
    nondegeneratePair_chordFlow (P i) (hσ).isNondegenerate
      (B₀).embedding (nativeTraceEndStageBrane hR hsmall e i).embedding
      (graphLagrangianObligation G φ Floer.V2.Label.vertex)
      (nativeTraceEndStageParam_isLagrangianEmbedding hR hsmall e i)
      (mixedStage_complementary_dimensions G φ i.1).symm (hEnd i)
  refine ⟨a,hnd,hFinite,?_⟩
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
  let Chords := Σ i : Finset E × Bool, nativeTraceEndFamilyChord G hR hsmall e (P i) i
  let : ∀ i : Finset E × Bool,
      Finite (nativeTraceEndFamilyChord G hR hsmall e (P i) i) := hFinite
  let : ∀ i : Finset E × Bool,
      Fintype (nativeTraceEndFamilyChord G hR hsmall e (P i) i) := fun _ ↦ Fintype.ofFinite _
  let : Fintype Chords := inferInstance
  let gaps (g : Chords) : ℝ := gap g.1 g.2
  by_cases h : (Finset.univ : Finset Chords).Nonempty
  · let m := Finset.univ.inf' h gaps
    have hm : 0 < m := (Finset.lt_inf'_iff h).2 fun q _ ↦ hPos q.1 q.2
    refine ⟨m/2,half_pos hm,gap,fun i g ↦ ⟨⟨half_pos hm,?_⟩,hReal i g⟩⟩
    exact (half_lt_self hm).trans_le
      (Finset.inf'_le gaps (Finset.mem_univ (⟨i,g⟩ : Chords)))
  · refine ⟨1,by norm_num,gap,fun i g ↦ ?_⟩
    exact (h ⟨⟨i,g⟩,Finset.mem_univ _⟩).elim

end JainFirst.Pairwise
