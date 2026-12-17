module

public import JainFirst.Pairwise.CylindricalGraphFredholmWeight
public import JainFirst.Pairwise.NativeCylindricalAdmissibleFamily
public import JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex

/-!
# Statements for the provable part of `cylindrical-test-curves--all-strip-fredholm`

Survey `cfs` (5 Dec 2026). **Statements only; nothing here is proved and nothing is assumed.**
This file records, as compiled `Prop`s, the exact Lean statements of the part of the action that the
survey found provable from proved nodes (plan: `research/agents/cyl_fredholm/survey/PLAN.md`).

* `FamilyCountWindow` — one window `(r, η)` serves every Hilbert parameter `b` of one retained
  admissible family `F` (`NativeCylindricalAdmissible.ActualFamily`, the object of the proved action
  `cylindrical-test-curves--admissible-perturbations`) and every strip of `F.data b` in the complete
  ordinary carrier of one test profile, with the same structure
  `MixedStageCobordismRelativeUniformStripFamily` as the proved baseline `ordinaryCountWindow`.
* `FamilyOrdinarySections` — Part A: such a window exists for the outgoing profile at every stage and
  for the incoming profile at every proper stage (`edge ∉ s`), chosen before `b` and before the strip.
* `FamilyCountCap` — Part A' in cap form: one `β > 0` below which every weight lies in every family
  window (composes by `min` with other caps).
* `FamilyJointCountSpectralWeight` — Part A' in selection form: the analogue of the proved
  `CylindricalGraphFredholm.exists_joint_count_spectral_weight` with the family windows in place of the
  baseline windows: one initial `δ > 0`, the original compact gaps and their `EndSpectralRealization`,
  and `δ` inside every family window.
* `FamilySelection` — the consumer shape: the selection type used by `JainFirst.Unconditional.CrossBlock`
  (`MixedStageCobordismRelativeUniformFamilySelection`) on the member `A = F.data b`, with the same `r η`
  for every `b`.

The moving-boundary comparison and homotopy strips (Part B) are not stated here: their native sections do
not exist yet in Lean (see the plan).
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalFredholm

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible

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
local notation "L₀" a:max profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- One window `(r, η)` serves every Hilbert parameter of the retained family `F` and every strip of
`F.data b` in the complete ordinary carrier of one test profile at stage `s`. -/
def FamilyCountWindow (a : Dart E → Vec3) {profile : ℝ → ℝ}
    (hprofile : ContDiff ℝ ∞ profile) (s : Finset E)
    (F : ActualFamily W edge hRef upper hUpper s a) (r η : ℝ) : Prop :=
  let j₀ := lowerEmbedding G φ edge (P a (∅,false)) hprofile
  let j₁ := upperEmbedding edge hR s
  ∀ (b : HilbertParameters) {input output : HamiltonianChord (F.data b) (L₀ a profile) (L₁ s)}
    (u : Strip (F.data b) input output),
    let h₀ : ∀ t, u.map (t,chordStart) ∈ range j₀ := fun t ↦
      mixedStageCobordismRelative_mem_range_of_eq j₀
        (lowerEmbedding_range G φ edge (P a (∅,false)) hprofile) (u.atLower t)
    let h₁ : ∀ t, u.map (t,chordFinish) ∈ range j₁ := fun t ↦
      mixedStageCobordismRelative_mem_range_of_eq j₁
        (upperEmbedding_range edge hR s) (u.atUpper t)
    Nonempty (MixedStageCobordismRelativeUniformStripFamily RD j₀ j₁ u h₀ h₁ r η)

/-- **Part A.** At the retained height (with the same compact endpoint hypotheses as the proved
baseline theorems `outgoing_uniform_sections` / `incoming_uniform_sections`), every retained admissible
family at stage `s` has one family window for the outgoing profile and, at proper stages, one for the
incoming profile; the window precedes the Hilbert parameter and the strip. -/
def FamilyOrdinarySections : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (s : Finset E) (F : ActualFamily W edge hRef upper hUpper s a),
    (∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      FamilyCountWindow G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile W.H (W.C + 1)) s F r η) ∧
    (edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      FamilyCountWindow G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile W.H (-W.C - 2)) s F r η)

/-- **Part A' (cap form).** For retained families fixed before the weight, one positive cap below which
every weight lies in every family window. This form composes by `min` with other cap-style weight
selections (for example the `continuation-analysis--common-weight` cap), so that one `δ` is retained. -/
def FamilyCountCap : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (Fam : ∀ s : Finset E, ActualFamily W edge hRef upper hUpper s a),
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
      (∀ s : Finset E, ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
        FamilyCountWindow G φ edge hRef upper hUpper hR W a
          (contDiff_cylindricalTestProfile W.H (W.C + 1)) s (Fam s) r η) ∧
      (∀ s : Finset E, edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
        FamilyCountWindow G φ edge hRef upper hUpper hR W a
          (contDiff_cylindricalTestProfile W.H (-W.C - 2)) s (Fam s) r η)

/-- **Part A' (selection form).** For retained families fixed before the weight, one initial positive weight works for the
original compact spectral data and lies in every family window (outgoing: all stages; incoming: proper
stages). This is `exists_joint_count_spectral_weight` with the family windows. -/
def FamilyJointCountSpectralWeight : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (Fam : ∀ s : Finset E, ActualFamily W edge hRef upper hUpper s a),
    ∃ δ > (0 : ℝ), ∃ gap : ∀ i : Finset E × Bool,
        nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (P a i) i → ℝ,
      (∀ i g, NativeInterface.AdmissibleWeight δ (gap i g) ∧
        EndSpectralRealization (P a i) B₀
          (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
          (chordFlow (P a i) 0) g (gap i g)) ∧
      (∀ s : Finset E, ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
        FamilyCountWindow G φ edge hRef upper hUpper hR W a
          (contDiff_cylindricalTestProfile W.H (W.C + 1)) s (Fam s) r η) ∧
      (∀ s : Finset E, edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
        FamilyCountWindow G φ edge hRef upper hUpper hR W a
          (contDiff_cylindricalTestProfile W.H (-W.C - 2)) s (Fam s) r η)

/-- The consumer shape: the `CrossBlock` selection on the member `F.data b`, for one profile and stage,
with `r η` independent of `b` (a direct corollary of `FamilyCountWindow` by choice). -/
def FamilySelection (a : Dart E → Vec3) {profile : ℝ → ℝ}
    (hprofile : ContDiff ℝ ∞ profile) (s : Finset E)
    (F : ActualFamily W edge hRef upper hUpper s a) (r η : ℝ) : Prop :=
  ∀ b : HilbertParameters,
    Nonempty (MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P a (∅,false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P a (∅,false)) hprofile)
      (upperEmbedding_range edge hR s) (F.data b) r η)

end JainFirst.Unconditional.CylindricalFredholm
