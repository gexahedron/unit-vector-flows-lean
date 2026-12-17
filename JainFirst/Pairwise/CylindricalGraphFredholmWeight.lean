module

public import JainFirst.Pairwise.CylindricalGraphFredholm
public import JainFirst.Pairwise.NativeCylindricalRetainedSpectralWeight
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# One initial weight for the original ordinary cylindrical count problems

This joint selector starts with the already retained height and reference
family.  It selects one weight together with the original compact spectral
realizations and the actual whole-strip section windows for every outgoing
stage and every proper incoming stage.  The finite intersection is taken
before any strip is chosen.  The actual frame, tube, zero-weight reference
section and weighted certificate remain those of the native construction.

There is deliberately no input consisting of an already retained weight:
this is an initial joint selection, not permission to change a downstream
weight.  Moving-boundary continuation and homotopy sections are not asserted.
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.CylindricalGraphFredholm

open Floer Floer.V4 GraphTrace NativeInterface.V2 NativeCylindricalGraph
  NativeCylindricalReindex NativeCylindricalOriginalEnds
  GraphCoefficients.NativeVertexSupport CylindricalGraphBraneAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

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
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "P" => originalHeightData hRef upper hUpper
local notation "A" s:max a:max => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "L₀" a:max profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- A fixed weight lies in an actual whole-strip analytic window.  Its
families contain the actual nonlinear section at that weight with the
same tube, physical symbol and zero-weight reference section. -/
def ordinaryCountWindow (a : Dart E → Vec3) {profile : ℝ → ℝ}
    (hprofile : ContDiff ℝ ∞ profile) (s : Finset E) (δ : ℝ) : Prop :=
  let j₀ := lowerEmbedding G φ edge (P a (∅,false)) hprofile
  let j₁ := upperEmbedding edge hR s
  ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
    ∀ {input output : HamiltonianChord (A s a) (L₀ a profile) (L₁ s)}
      (u : Strip (A s a) input output),
      let h₀ : ∀ t, u.map (t,chordStart) ∈ range j₀ := fun t ↦
        mixedStageCobordismRelative_mem_range_of_eq j₀
          (lowerEmbedding_range G φ edge (P a (∅,false)) hprofile) (u.atLower t)
      let h₁ : ∀ t, u.map (t,chordFinish) ∈ range j₁ := fun t ↦
        mixedStageCobordismRelative_mem_range_of_eq j₁
          (upperEmbedding_range edge hR s) (u.atUpper t)
      Nonempty (MixedStageCobordismRelativeUniformStripFamily RD j₀ j₁ u h₀ h₁ r η)

/-- One positive initial weight works simultaneously for the original
compact spectral data and every complete ordinary cylindrical count
carrier, at the same retained height and prescribed references. -/
theorem exists_joint_count_spectral_weight (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)))) :
    ∃ δ > (0 : ℝ), ∃ gap : ∀ i : Finset E × Bool,
        nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (P a i) i → ℝ,
      (∀ i g, NativeInterface.AdmissibleWeight δ (gap i g) ∧
        EndSpectralRealization (P a i) B₀
          (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
          (chordFlow (P a i) 0) g (gap i g)) ∧
      (∀ s : Finset E, ordinaryCountWindow G φ edge hRef upper hUpper hR a
        (contDiff_cylindricalTestProfile W.H (W.C + 1)) s δ) ∧
      (∀ s : Finset E, edge ∉ s → ordinaryCountWindow G φ edge hRef upper hUpper hR a
        (contDiff_cylindricalTestProfile W.H (-W.C - 2)) s δ) := by
  classical
  obtain ⟨δ₀, hδ₀, gap, hgap⟩ :=
    nativeTraceEnds_uniform_spectralWeight_of_retainedFamily_endpoints G φ hR
      (Fact.out (p := R < 1 / 8)) edge (P a) hEnd hFinite
  choose rout hrout ηout hηout hout using
    (fun s : Finset E ↦ outgoing_uniform_sections G φ edge hRef upper hUpper hR W a hEnd hFinite s)
  let ProperStage := {s : Finset E // edge ∉ s}
  let : Nonempty ProperStage := ⟨⟨∅, Finset.notMem_empty edge⟩⟩
  choose rin hrin ηin hηin hin using
    (fun s : ProperStage ↦ incoming_uniform_sections G φ edge hRef upper hUpper hR W a
      hEnd hFinite s.val s.property)
  let capOut := Finset.univ.inf' (Finset.univ_nonempty (α := Finset E)) ηout
  let capIn := Finset.univ.inf' (Finset.univ_nonempty (α := ProperStage)) ηin
  have hOut : 0 < capOut := (Finset.lt_inf'_iff _).2 fun s _ ↦ hηout s
  have hIn : 0 < capIn := (Finset.lt_inf'_iff _).2 fun s _ ↦ hηin s
  let cap := min δ₀ (min capOut capIn)
  have hcap : 0 < cap := lt_min hδ₀ (lt_min hOut hIn)
  let δ := cap / 2
  have hδ : 0 < δ := half_pos hcap
  have hδcap : δ < cap := half_lt_self hcap
  have hδbase : δ < δ₀ := hδcap.trans_le (min_le_left _ _)
  have hδout (s : Finset E) : δ < ηout s :=
    (hδcap.trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans_le
      (Finset.inf'_le ηout (Finset.mem_univ s))
  have hδin (s : ProperStage) : δ < ηin s :=
    (hδcap.trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans_le
      (Finset.inf'_le ηin (Finset.mem_univ s))
  refine ⟨δ, hδ, gap, ?_, ?_, ?_⟩
  · intro i g
    exact ⟨⟨hδ, hδbase.trans (hgap i g).1.2⟩, (hgap i g).2⟩
  · intro s
    exact ⟨rout s, hrout s, ηout s, hηout s, hδout s, (hout s).1, (hout s).2⟩
  · intro s he
    let t : ProperStage := ⟨s, he⟩
    exact ⟨rin t, hrin t, ηin t, hηin t, hδin t, (hin t).1, (hin t).2⟩

end JainFirst.Pairwise.CylindricalGraphFredholm
