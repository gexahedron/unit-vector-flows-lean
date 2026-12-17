module

public import JainFirst.Unconditional.ContinuationWeight.Interfaces
public import JainFirst.Pairwise.CylindricalGraphFredholmWeight
public import JainFirst.Pairwise.NativeCylindricalRetainedSpectralWeight
import all JainFirst.Pairwise.CylindricalGraphBraneAttachment
import all JainFirst.Pairwise.CylindricalGraphFredholmTransversality
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.NativeInterface.V2.Application
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all TauCeti.Geometry.Manifold.Diffeomorph.Prod

/-!
# Common continuation weight across all retained cylindrical endpoints

At the ALREADY retained cylindrical height `a_cyl` and references `(hRef, upper, hUpper, hR, W)`
(never reselecting height or altering any end operator):

1. `exists_cylindricalCompactEnds_cap`: produces one positive cap `β_compact > 0` such that every
   `δ ∈ (0, β_compact)` satisfies `CylindricalCompactEndsAdmissible` across all `i : Finset E × Bool`,
   covering BOTH `originalHeightData` (physical compact ends) AND `originalFinalData` (final-time
   compact ends, with the exact same spectral gaps and `ZeroHEndRateWitness` above `δ`).
2. `exists_cylindricalEdgeEnds_cap`: produces one positive cap `β_edge > 0` such that every
   `δ ∈ (0, β_edge)` satisfies `CylindricalEdgeEndsAdmissible` across all outgoing stages
   `s : Finset E` and all proper incoming stages `s` (`edge ∉ s`), covering literal
   `NondegeneratePair`, literal noncompact `EndSpectralRealization`, `ordinaryCountWindow`, AND
   `ZeroHEndRateWitness` above `δ` over `actualSharedData`, `lowerBrane`, and `upperBrane`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationWeight

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "σₛ" => sphereProductForm D
local notation "hσₛ" => sphereProductForm_isSymplectic D
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "P" => originalHeightData hRef upper hUpper

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

private theorem ordinaryCountWindow_mono (a_cyl : D → Vec3) {profile : ℝ → ℝ}
    (hprofile : ContDiff ℝ ∞ profile) (s : Finset E) {δ' δ : ℝ} (hle : δ' ≤ δ)
    (h : ordinaryCountWindow G φ edge hRef upper hUpper hR a_cyl hprofile s δ) :
    ordinaryCountWindow G φ edge hRef upper hUpper hR a_cyl hprofile s δ' := by
  obtain ⟨r, hr, η, hη, hδη, hηr, hfam⟩ := h
  exact ⟨r, hr, η, hη, hle.trans_lt hδη, hηr, hfam⟩

/-! ## 1. Compact cylindrical endpoints (`originalHeightData` and `originalFinalData`) -/

/-- One positive cap `β_compact > 0` at the retained height `a_cyl` covers every compact
cylindrical physical end `originalHeightData` and final-time end `originalFinalData`
(`i : Finset E × Bool`), including literal `EndSpectralRealization` at identical gaps and
`ZeroHEndRateWitness` strictly above `δ`. -/
theorem exists_cylindricalCompactEnds_cap (a_cyl : D → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a_cyl i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a_cyl i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)))) :
    ∃ β > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ < β →
      CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a_cyl δ := by
  classical
  have hFin_fam (i : Finset E × Bool) :
      Finite (nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (P a_cyl i) i) := by
    change Finite (HamiltonianChord (P a_cyl i) G.vertexConstraint
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
    rw [nativeTraceEndStageBrane_support]
    exact hFinite i
  obtain ⟨δ₀, hδ₀, gap, hgap⟩ :=
    nativeTraceEnds_uniform_spectralWeight_of_retainedFamily_endpoints G φ hR
      (Fact.out (p := R < 1 / 8)) edge (P a_cyl) hEnd hFin_fam
  have hLowEmb := graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex
  have hLowInj : Injective (B₀).embedding := hLowEmb.isEmbedding.injective
  have hLowMd : MDifferentiable (B₀).model Iₛ (B₀).embedding :=
    hLowEmb.isImmersion.contMDiff.mdifferentiable (by simp)
  have hnd (i : Finset E × Bool) :
      NondegeneratePair (I₀ := (B₀).model)
        (I₁ := (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model)
        (P a_cyl i) (hσₛ).isNondegenerate (B₀).embedding
        (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).embedding
        (chordFlow (P a_cyl i) 0) :=
    nondegeneratePair_chordFlow (P a_cyl i) (hσₛ).isNondegenerate (B₀).embedding
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).embedding
      hLowEmb (nativeTraceEndStageParam_isLagrangianEmbedding hR (Fact.out (p := R < 1 / 8)) edge i)
      (mixedStage_complementary_dimensions G φ i.1).symm (hEnd i)
  have hnd_fin (i : Finset E × Bool) :
      NondegeneratePair (I₀ := (chordFinalLowerBrane (P a_cyl i) B₀).model)
        (I₁ := (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model)
        (originalFinalData hRef upper hUpper a_cyl i) (hσₛ).isNondegenerate
        (chordFinalLowerBrane (P a_cyl i) B₀).embedding
        (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).embedding
        (fun _ x ↦ x) :=
    nondegeneratePair_chordFinalFrame (P a_cyl i) hσₛ B₀
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i) (hnd i)
  have hrate_each (i : Finset E × Bool) := by
    have : (chordFinalLowerBrane (P a_cyl i) B₀).model.Boundaryless :=
      inferInstanceAs (IV).Boundaryless
    have : IsManifold (chordFinalLowerBrane (P a_cyl i) B₀).model ∞
        (chordFinalLowerBrane (P a_cyl i) B₀).carrier :=
      inferInstanceAs (IsManifold IV ∞ (V → TrineLevel))
    have : (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model.Boundaryless :=
      inferInstanceAs (nativeStageModel i.1).Boundaryless
    have : IsManifold (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model ∞
        (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).carrier :=
      inferInstanceAs (IsManifold (nativeStageModel i.1) ∞ (NativeStageCarrier i.1))
    exact exists_zeroH_pair_rateCap
      (I₀ := (chordFinalLowerBrane (P a_cyl i) B₀).model)
      (I₁ := (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).model)
      hσₛ (originalFinalData hRef upper hUpper a_cyl i)
      (originalFinalData_hamiltonian hRef upper hUpper a_cyl i)
      (L₀ := chordFinalLower (P a_cyl i) G.vertexConstraint)
      (L₁ := (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
      (by
        change (chordFinalLowerBrane (P a_cyl i) B₀).support = _
        rw [chordFinalLowerBrane_support, graphBranes_support G φ JainFirst.Floer.V2.Label.vertex]
        rfl)
      rfl
      (hnd_fin i)
      (by
        have : Finite (HamiltonianChord (P a_cyl i) G.vertexConstraint
            (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support) := hFin_fam i
        exact Finite.of_equiv _ (chordFinalFrameChordEquiv (P a_cyl i) hσₛ))
  choose ρ hρ hWit using hrate_each
  let ρ_min := Finset.univ.inf' (Finset.univ_nonempty (α := Finset E × Bool)) ρ
  have hρ_min : 0 < ρ_min := (Finset.lt_inf'_iff _).2 fun i _ ↦ hρ i
  let β := min δ₀ ρ_min
  have hβ : 0 < β := lt_min hδ₀ hρ_min
  refine ⟨β, hβ, fun δ hδ hδβ ↦ ⟨hδ, fun i ↦ ?_⟩⟩
  have hδ0 : δ < δ₀ := hδβ.trans_le (min_le_left _ _)
  have hδρ : δ < ρ i :=
    (hδβ.trans_le (min_le_right _ _)).trans_le (Finset.inf'_le ρ (Finset.mem_univ i))
  refine ⟨hnd i, hnd_fin i, fun g ↦ ?_, fun g out ↦ ?_⟩
  · refine ⟨gap i g, admissibleWeight_mono hδ hδ0.le (hgap i g).1, (hgap i g).2, ?_⟩
    exact endSpectralRealization_chordFinalFrame (P a_cyl i) hσₛ B₀
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex) rfl hLowInj hLowMd g (hgap i g).2
  · let g' := chordFinalFrameChord (P a_cyl i) hσₛ g
    obtain ⟨p, q, hp, hq, W, hW⟩ := hWit i g' out
    rw [chordFinalFrameChord_apply] at hp hq
    exact ⟨p, q, hp, hq, W, hδρ.trans hW⟩

/-! ## 2. Noncompact edge-first cylindrical endpoints (`actualSharedData`) -/

/-- One positive cap `β_edge > 0` at the retained height `a_cyl` covers every outgoing stage
`s : Finset E` and every proper incoming stage `s` (`edge ∉ s`) on the noncompact edge-first
ambient `CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)`. -/
theorem exists_cylindricalEdgeEnds_cap (W : NativeCylindricalTestWindow hR) (a_cyl : D → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a_cyl i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a_cyl i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)))) :
    ∃ β > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ < β →
      CylindricalEdgeEndsAdmissible G φ edge hRef upper hUpper hR W a_cyl δ := by
  classical
  let hA := SmoothTwoForm.IsSymplectic.prod
    GraphTrace.cylindricalTraceAmbientForm_isSymplectic
    (sphereProductForm_isSymplectic (RemainingDart edge))
  let A (s : Finset E) :=
    actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im)
  let hprof_out : ContDiff ℝ ∞ W.outgoingProfile :=
    contDiff_cylindricalTestProfile W.H (W.C + 1)
  let hprof_in : ContDiff ℝ ∞ W.incomingProfile :=
    contDiff_cylindricalTestProfile W.H (-W.C - 2)
  let L₀_out := lowerBrane G φ edge (P a_cyl (∅, false)) hprof_out
  let L₀_in := lowerBrane G φ edge (P a_cyl (∅, false)) hprof_in
  obtain ⟨δ_win, hδ_win, _, _, hWin_out, hWin_in⟩ :=
    exists_joint_count_spectral_weight G φ edge hRef upper hUpper hR W a_cyl hEnd hFinite
  have hnd_out (s : Finset E) :
      NondegeneratePair (I₀ := L₀_out.model) (I₁ := (upperBrane edge hR s).model)
        (A s) hA.isNondegenerate L₀_out.embedding (upperBrane edge hR s).embedding
        (fun _ x ↦ x) := by
    refine nondegeneratePair_zero (A s) hA.isNondegenerate L₀_out.embedding
      (upperBrane edge hR s).embedding
      (lowerBrane_isLagrangian G φ edge (P a_cyl (∅, false)) hprof_out)
      (upperBrane_isLagrangian edge hR s)
      (actualSharedData_hamiltonian edge hRef upper hUpper s a_cyl
        (R * GraphTrace.horizontalTraceRotation.im)) ?_
    intro p q hpq
    have hcomp := retained_outgoing_tangent_isCompl G φ edge hR W hRef upper hUpper a_cyl
      hEnd s p q hpq
    change IsCompl (mfderiv L₀_out.model _ L₀_out.embedding p).range
      ((mfderiv (upperBrane edge hR s).model _ (upperBrane edge hR s).embedding q).range.map
        LinearMap.id)
    rw [Submodule.map_id]
    dsimp only [L₀_out, lowerBrane, upperBrane]
    exact hcomp
  have hnd_in (s : Finset E) (he : edge ∉ s) :
      NondegeneratePair (I₀ := L₀_in.model) (I₁ := (upperBrane edge hR s).model)
        (A s) hA.isNondegenerate L₀_in.embedding (upperBrane edge hR s).embedding
        (fun _ x ↦ x) := by
    refine nondegeneratePair_zero (A s) hA.isNondegenerate L₀_in.embedding
      (upperBrane edge hR s).embedding
      (lowerBrane_isLagrangian G φ edge (P a_cyl (∅, false)) hprof_in)
      (upperBrane_isLagrangian edge hR s)
      (actualSharedData_hamiltonian edge hRef upper hUpper s a_cyl
        (R * GraphTrace.horizontalTraceRotation.im)) ?_
    intro p q hpq
    have hcomp := retained_incoming_tangent_isCompl G φ edge hR W hRef upper hUpper a_cyl
      hEnd s he p q hpq
    change IsCompl (mfderiv L₀_in.model _ L₀_in.embedding p).range
      ((mfderiv (upperBrane edge hR s).model _ (upperBrane edge hR s).embedding q).range.map
        LinearMap.id)
    rw [Submodule.map_id]
    dsimp only [L₀_in, lowerBrane, upperBrane]
    exact hcomp
  have hspec_out (s : Finset E) :=
    exists_uniform_zeroH_endSpectralCap (A s) hA.isNondegenerate
      (actualSharedData_hamiltonian edge hRef upper hUpper s a_cyl
        (R * GraphTrace.horizontalTraceRotation.im))
      L₀_out (upperBrane edge hR s) rfl rfl (hnd_out s)
      (outgoingChords_finite G φ edge hRef upper hUpper W a_cyl hFinite s)
  choose m_out hm_out gap_out hgap_out using hspec_out
  have hrate_out (s : Finset E) := by
    have : L₀_out.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod IV).Boundaryless
    have : IsManifold L₀_out.model ∞ L₀_out.carrier :=
      lowerBrane_isManifold G φ edge (P a_cyl (∅, false)) hprof_out
    have : (upperBrane edge hR s).model.Boundaryless :=
      inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
    have : IsManifold (upperBrane edge hR s).model ∞ (upperBrane edge hR s).carrier :=
      upperBrane_isManifold edge hR s
    exact exists_zeroH_pair_rateCap (I₀ := L₀_out.model) (I₁ := (upperBrane edge hR s).model)
      hA (A s)
      (actualSharedData_hamiltonian edge hRef upper hUpper s a_cyl
        (R * GraphTrace.horizontalTraceRotation.im))
      rfl rfl (hnd_out s)
      (outgoingChords_finite G φ edge hRef upper hUpper W a_cyl hFinite s)
  choose ρ_out hρ_out hWit_out using hrate_out
  let ProperStage := {s : Finset E // edge ∉ s}
  let : Nonempty ProperStage := ⟨⟨∅, Finset.notMem_empty edge⟩⟩
  have hspec_in (s : ProperStage) :=
    exists_uniform_zeroH_endSpectralCap (A s.val) hA.isNondegenerate
      (actualSharedData_hamiltonian edge hRef upper hUpper s.val a_cyl
        (R * GraphTrace.horizontalTraceRotation.im))
      L₀_in (upperBrane edge hR s.val) rfl rfl (hnd_in s.val s.property)
      (incomingChords_finite G φ edge hRef upper hUpper W a_cyl hFinite s.val s.property)
  choose m_in hm_in gap_in hgap_in using hspec_in
  have hrate_in (s : ProperStage) := by
    have : L₀_in.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod IV).Boundaryless
    have : IsManifold L₀_in.model ∞ L₀_in.carrier :=
      lowerBrane_isManifold G φ edge (P a_cyl (∅, false)) hprof_in
    have : (upperBrane edge hR s.val).model.Boundaryless :=
      inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s.val))).Boundaryless
    have : IsManifold (upperBrane edge hR s.val).model ∞ (upperBrane edge hR s.val).carrier :=
      upperBrane_isManifold edge hR s.val
    exact exists_zeroH_pair_rateCap (I₀ := L₀_in.model) (I₁ := (upperBrane edge hR s.val).model)
      hA (A s.val)
      (actualSharedData_hamiltonian edge hRef upper hUpper s.val a_cyl
        (R * GraphTrace.horizontalTraceRotation.im))
      rfl rfl (hnd_in s.val s.property)
      (incomingChords_finite G φ edge hRef upper hUpper W a_cyl hFinite s.val s.property)
  choose ρ_in hρ_in hWit_in using hrate_in
  let cap_mout := Finset.univ.inf' (Finset.univ_nonempty (α := Finset E)) m_out
  let cap_rout := Finset.univ.inf' (Finset.univ_nonempty (α := Finset E)) ρ_out
  let cap_min := Finset.univ.inf' (Finset.univ_nonempty (α := ProperStage)) m_in
  let cap_rin := Finset.univ.inf' (Finset.univ_nonempty (α := ProperStage)) ρ_in
  have hcmout : 0 < cap_mout := (Finset.lt_inf'_iff _).2 fun s _ ↦ hm_out s
  have hcrout : 0 < cap_rout := (Finset.lt_inf'_iff _).2 fun s _ ↦ hρ_out s
  have hcmin : 0 < cap_min := (Finset.lt_inf'_iff _).2 fun s _ ↦ hm_in s
  have hcrin : 0 < cap_rin := (Finset.lt_inf'_iff _).2 fun s _ ↦ hρ_in s
  let β := min δ_win (min (min cap_mout cap_rout) (min cap_min cap_rin))
  have hβ : 0 < β := lt_min hδ_win (lt_min (lt_min hcmout hcrout) (lt_min hcmin hcrin))
  refine ⟨β, hβ, fun δ hδ hδβ ↦ ⟨hδ, fun s ↦ ?_, fun s he ↦ ?_⟩⟩
  · have hδw : δ ≤ δ_win := (hδβ.trans_le (min_le_left _ _)).le
    have hδm : δ < m_out s :=
      (hδβ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))).trans_le
        (Finset.inf'_le m_out (Finset.mem_univ s))
    have hδr : δ < ρ_out s :=
      (hδβ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))).trans_le
        (Finset.inf'_le ρ_out (Finset.mem_univ s))
    refine ⟨hnd_out s, fun g ↦ ⟨gap_out s g, ⟨hδ, hδm.trans (hgap_out s g).1⟩, (hgap_out s g).2⟩,
      ordinaryCountWindow_mono G φ edge hRef upper hUpper hR a_cyl hprof_out s hδw (hWin_out s),
      fun g out ↦ ?_⟩
    obtain ⟨p, q, hp, hq, Wit, hWit⟩ := hWit_out s g out
    exact ⟨p, q, hp, hq, Wit, hδr.trans hWit⟩
  · let t : ProperStage := ⟨s, he⟩
    have hδw : δ ≤ δ_win := (hδβ.trans_le (min_le_left _ _)).le
    have hδm : δ < m_in t :=
      (hδβ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).trans_le
        (Finset.inf'_le m_in (Finset.mem_univ t))
    have hδr : δ < ρ_in t :=
      (hδβ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_le
        (Finset.inf'_le ρ_in (Finset.mem_univ t))
    refine ⟨hnd_in s he, fun g ↦ ⟨gap_in t g, ⟨hδ, hδm.trans (hgap_in t g).1⟩, (hgap_in t g).2⟩,
      ordinaryCountWindow_mono G φ edge hRef upper hUpper hR a_cyl hprof_in s hδw (hWin_in s he),
      fun g out ↦ ?_⟩
    obtain ⟨p, q, hp, hq, Wit, hWit⟩ := hWit_in t g out
    exact ⟨p, q, hp, hq, Wit, hδr.trans hWit⟩

end JainFirst.Unconditional.ContinuationWeight
