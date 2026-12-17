module

public import JainFirst.Unconditional.CylindricalRegularity.Aligned.Interfaces
public import JainFirst.Unconditional.CylindricalRegularity.Stationary.Family
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Main
public import JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm
public import JainFirst.Pairwise.HamiltonianImageContinuationData

/-!
# Stationary regularity on the retained two-parameter cylindrical families

Closes `cylindrical-test-curves--stationary-regularity` for the literal retained
two-parameter families `retainedFamily hQ W p s` and their members
`retainedData hQ W p s b` over `EndMembers` and `EndCollar`.

At every stage `s` (outgoing) and every proper stage `edge ∉ s` (incoming), the
generic constant-model theorem `Stationary.exists_stationaryRegular_cap` is applied
directly to the two-parameter family
`(p, b) ↦ retainedData hQ W p s b` over the fixed seed baseline `A₀ s` and the
common closed frozen set `frozenSet hQ W s` (`retainedData_frozen_seed`,
`outgoingChord_not_mem_frozenSet`, `incomingChord_not_mem_frozenSet`). Taking the
minimum over the finitely many stages and proper stages yields one cap `β > 0`
preceding `δ`, `p*`, the member selections, and `b`. Chart conjugacy
(`Conjugacy.levelRegular_of_actualStripStateRegular`) transfers realized-chart
regularity to `CrossBlock.LevelRegular` for every member selection in a window
containing `δ`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Aligned

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Pairwise.NativeCylindricalAlignedChords
  JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR)
  (hU : EndCollar G edge hRef upper hUpper hR a U)

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a
local notation "A₀" s:max => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance alignedStationaryChartedInst : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance alignedStationaryManifoldInst : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance alignedStationaryVec3FactInst : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨by simp [Vec3]⟩

local instance alignedStationarySphereManifoldInst : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local instance alignedStationaryProductManifoldInst {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

include hU in
/-- One `(p, b)`-uniform stationary cap for the outgoing profile at a stage `s`:
below this cap, every stationary outgoing strip of every retained member
`retainedData hQ W p s b` is regular in a realized native chart with the two literal
embedding branes. -/
theorem retained_outgoing_stationary_actual_cap (s : Finset E) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → ∀ (p b : HilbertParameters)
      {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
      (u : Strip (retainedData hQ W p s b) input output),
      ¬ u.Nonstationary →
      ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane
          (lowerEmbedding G φ edge (P (∅, false))
            (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u := by
  classical
  let hprofile : ContDiff ℝ ∞ (WB).outgoingProfile :=
    contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
  let j₀ := lowerEmbedding G φ edge (P (∅, false)) hprofile
  let j₁ := upperEmbedding edge hR s
  have hRange₀ : range j₀ = L₀ (WB).outgoingProfile :=
    lowerEmbedding_range G φ edge (P (∅, false)) hprofile
  have hRange₁ : range j₁ = L₁ s := upperEmbedding_range edge hR s
  have hZeroA : ∀ t x, (A₀ s).hamiltonian (t, x) = 0 := fun t x ↦
    actualSharedData_hamiltonian edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im) t x
  have : Finite (HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s)) :=
    selectedHeight_outgoing_finite G hRef upper hUpper edge WB
      (Fact.out (p := R < 1 / 8)) a (retained_seed_chords_finite hQ) s
  have hp0 (c : HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s)) :
      ∃ x, j₀ x = c.val chordStart :=
    Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₀ : _ → _) hRange₀ c.property.1)
  have hq0 (c : HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s)) :
      ∃ y, j₁ y = c.val chordStart := by
    obtain ⟨y, hy⟩ := Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₁ : _ → _) hRange₁ c.property.2.1)
    exact ⟨y, hy.trans
      (Native.Gluing.chord_constant_of_zeroHamiltonian (A₀ s) hZeroA c chordFinish)⟩
  choose x₀ hx₀ using hp0
  choose x₁ hx₁ using hq0
  have hEndK (c : HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s))
      (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      (t, j₀ (x₀ c)) ∉ frozenSet hQ W s := by
    rw [hx₀ c]
    exact outgoingChord_not_mem_frozenSet hQ W s hU (A₀ s) hZeroA c t chordStart
  obtain ⟨β, hβ, hreg⟩ :=
    Stationary.exists_stationaryRegular_cap
      (i := cobordismFixedBoundary_fullAmbientInclusion RD) (A := A₀ s)
      (NativeCylindricalAdmissible.form_isSymplectic RD)
      (stripData_freezeSmooth_compatible (A₀ s) 0)
      (lowerEmbedding_isLagrangian G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_isLagrangian edge hR s)
      (norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion RD)
      hRange₀ hRange₁
      (fun k : HilbertParameters × HilbertParameters ↦ retainedData hQ W k.1 s k.2)
      (fun k t x ↦ retainedData_hamiltonian_zero hQ W s k.1 k.2 t x)
      x₀ x₁ (fun c ↦ (hx₀ c).trans (hx₁ c).symm)
      (fun c ↦ retained_outgoing_tangent_isCompl G φ edge hR WB hRef upper hUpper a
        (retained_seed_endpoints hQ) s (x₀ c) (x₁ c) ((hx₀ c).trans (hx₁ c).symm))
      (fun k g ↦ ⟨(seedChordEquiv hRef upper hUpper
        (retainedFamily hQ W k.1 s) k.2 _ _).symm g, hx₀ _⟩)
      (frozenSet_isClosed hQ W s) hEndK
      (fun k z hz ↦ retainedData_frozen_seed hQ W s k.1 k.2 z hz)
  exact ⟨β, hβ, fun δ hδ hδβ p b _ _ u hu ↦ hreg δ hδ hδβ (p, b) u hu⟩

include hU in
/-- One `(p, b)`-uniform stationary cap for the incoming profile at a proper stage
`s` (`edge ∉ s`): below this cap, every stationary incoming strip of every retained
member `retainedData hQ W p s b` is regular in a realized native chart with the two
literal embedding branes. -/
theorem retained_incoming_stationary_actual_cap (s : Finset E) (he : edge ∉ s) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → ∀ (p b : HilbertParameters)
      {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)}
      (u : Strip (retainedData hQ W p s b) input output),
      ¬ u.Nonstationary →
      ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane
          (lowerEmbedding G φ edge (P (∅, false))
            (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u := by
  classical
  let hprofile : ContDiff ℝ ∞ (WB).incomingProfile :=
    contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
  let j₀ := lowerEmbedding G φ edge (P (∅, false)) hprofile
  let j₁ := upperEmbedding edge hR s
  have hRange₀ : range j₀ = L₀ (WB).incomingProfile :=
    lowerEmbedding_range G φ edge (P (∅, false)) hprofile
  have hRange₁ : range j₁ = L₁ s := upperEmbedding_range edge hR s
  have hZeroA : ∀ t x, (A₀ s).hamiltonian (t, x) = 0 := fun t x ↦
    actualSharedData_hamiltonian edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im) t x
  have : Finite (HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s)) :=
    selectedHeight_incoming_finite G hRef upper hUpper edge WB
      (Fact.out (p := R < 1 / 8)) a (retained_seed_chords_finite hQ) s he
  have hp0 (c : HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s)) :
      ∃ x, j₀ x = c.val chordStart :=
    Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₀ : _ → _) hRange₀ c.property.1)
  have hq0 (c : HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s)) :
      ∃ y, j₁ y = c.val chordStart := by
    obtain ⟨y, hy⟩ := Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₁ : _ → _) hRange₁ c.property.2.1)
    exact ⟨y, hy.trans
      (Native.Gluing.chord_constant_of_zeroHamiltonian (A₀ s) hZeroA c chordFinish)⟩
  choose x₀ hx₀ using hp0
  choose x₁ hx₁ using hq0
  have hEndK (c : HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s))
      (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      (t, j₀ (x₀ c)) ∉ frozenSet hQ W s := by
    rw [hx₀ c]
    exact incomingChord_not_mem_frozenSet hQ W s hU (A₀ s) hZeroA he c t chordStart
  obtain ⟨β, hβ, hreg⟩ :=
    Stationary.exists_stationaryRegular_cap
      (i := cobordismFixedBoundary_fullAmbientInclusion RD) (A := A₀ s)
      (NativeCylindricalAdmissible.form_isSymplectic RD)
      (stripData_freezeSmooth_compatible (A₀ s) 0)
      (lowerEmbedding_isLagrangian G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_isLagrangian edge hR s)
      (norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion RD)
      hRange₀ hRange₁
      (fun k : HilbertParameters × HilbertParameters ↦ retainedData hQ W k.1 s k.2)
      (fun k t x ↦ retainedData_hamiltonian_zero hQ W s k.1 k.2 t x)
      x₀ x₁ (fun c ↦ (hx₀ c).trans (hx₁ c).symm)
      (fun c ↦ retained_incoming_tangent_isCompl G φ edge hR WB hRef upper hUpper a
        (retained_seed_endpoints hQ) s he (x₀ c) (x₁ c) ((hx₀ c).trans (hx₁ c).symm))
      (fun k g ↦ ⟨(seedChordEquiv hRef upper hUpper
        (retainedFamily hQ W k.1 s) k.2 _ _).symm g, hx₀ _⟩)
      (frozenSet_isClosed hQ W s) hEndK
      (fun k z hz ↦ retainedData_frozen_seed hQ W s k.1 k.2 z hz)
  exact ⟨β, hβ, fun δ hδ hδβ p b _ _ u hu ↦ hreg δ hδ hδβ (p, b) u hu⟩

include hU in
/-- One cap `β > 0` across all stages and both ordinary profiles, fixed before `δ`, `p`,
and `b`, below which every stationary strip of every retained member `retainedData hQ W p s b`
is regular in a realized native chart with the two literal embedding branes. -/
theorem retainedStationaryActualRegularity :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → RetainedStationaryActualAt hQ W δ := by
  classical
  choose βo hβo hreso using fun s : Finset E ↦
    retained_outgoing_stationary_actual_cap hQ W hU s
  let ProperStage := {s : Finset E // edge ∉ s}
  let : Nonempty ProperStage := ⟨⟨∅, Finset.notMem_empty edge⟩⟩
  choose βi hβi hresi using fun t : ProperStage ↦
    retained_incoming_stationary_actual_cap hQ W hU t.val t.property
  let β₁ := Finset.univ.inf' (Finset.univ_nonempty (α := Finset E)) βo
  let β₂ := Finset.univ.inf' (Finset.univ_nonempty (α := ProperStage)) βi
  have hβ₁ : 0 < β₁ := (Finset.lt_inf'_iff _).2 fun s _ ↦ hβo s
  have hβ₂ : 0 < β₂ := (Finset.lt_inf'_iff _).2 fun t _ ↦ hβi t
  refine ⟨min β₁ β₂, lt_min hβ₁ hβ₂, fun δ hδ hδβ ↦ ⟨?_, ?_⟩⟩
  · intro p s b input output u hu
    exact hreso s δ hδ
      (hδβ.trans_le ((min_le_left _ _).trans (Finset.inf'_le βo (Finset.mem_univ s)))) p b u hu
  · intro p s hs b input output u hu
    exact hresi ⟨s, hs⟩ δ hδ
      (hδβ.trans_le ((min_le_right _ _).trans (Finset.inf'_le βi (Finset.mem_univ ⟨s, hs⟩))))
      p b u hu

/-- Chart conjugacy transfers `RetainedStationaryActualAt` to `RetainedStationaryRegularAt`
at the exact same positive weight `δ`, for every member selection in a window containing `δ`. -/
theorem retainedStationaryRegularAt_of_actual {δ : ℝ} (hδ : 0 < δ)
    (hAct : RetainedStationaryActualAt hQ W δ) :
    RetainedStationaryRegularAt hQ W δ := by
  refine ⟨?_, ?_⟩
  · intro p s b r η sel hδη input output u hu
    exact Conjugacy.levelRegular_of_actualStripStateRegular RD _ _ _ _ sel
      (retainedData_hamiltonian_zero hQ W s p b) hδ hδη u (hAct.1 p s b u hu)
  · intro p s hs b r η sel hδη input output u hu
    exact Conjugacy.levelRegular_of_actualStripStateRegular RD _ _ _ _ sel
      (retainedData_hamiltonian_zero hQ W s p b) hδ hδη u (hAct.2 p s hs b u hu)

include hU in
/-- **Closing theorem for `cylindrical-test-curves--stationary-regularity`.**
For the retained admissible families `retainedFamily hQ W p s` over the end family `EndMembers`
and collar `EndCollar`, there is one cap `β > 0`, fixed before the end tuple `p*`, the
selections, the weight `δ`, and the Hilbert parameter `b`, such that for every weight
`0 < δ < β`, every parameter `p` (in particular `p*`), every member selection in a window
`(r, η)` with `δ < η`, and every Hilbert parameter `b`, every stationary strip of
`retainedData hQ W p s b` is `CrossBlock.LevelRegular` for the selection at `δ`, for the
outgoing profile at every stage and the incoming profile at every proper stage (`edge ∉ s`). -/
theorem retainedStationaryRegularity : RetainedStationaryRegularity hQ W := by
  obtain ⟨β, hβ, hAct⟩ := retainedStationaryActualRegularity hQ W hU
  exact ⟨β, hβ, fun δ hδ hδβ ↦ retainedStationaryRegularAt_of_actual hQ W hδ (hAct δ hδ hδβ)⟩

/-- Family-selection and residual-filter view of `RetainedStationaryRegularAt` at a fixed
end parameter `p`, matching the consumer signature of `cylindrical-test-curves--all-strip-regularity`. -/
theorem retainedStationaryRegularAt_residual {δ : ℝ}
    (hStat : RetainedStationaryRegularAt hQ W δ) (p : HilbertParameters) :
    (∀ (s : Finset E) {r η : ℝ}
      (sel : RetainedMemberSelections hQ W
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s r η),
      δ < η →
      ∀ᶠ b in residual HilbertParameters,
        ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
          (u : Strip (retainedData hQ W p s b) input output),
          StripClass.stationary.mem u →
          RetainedLevelRegular hQ W
            (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s b (sel b) δ u) ∧
    (∀ (s : Finset E), edge ∉ s → ∀ {r η : ℝ}
      (sel : RetainedMemberSelections hQ W
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s r η),
      δ < η →
      ∀ᶠ b in residual HilbertParameters,
        ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)}
          (u : Strip (retainedData hQ W p s b) input output),
          StripClass.stationary.mem u →
          RetainedLevelRegular hQ W
            (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b (sel b) δ u) :=
  ⟨fun s _ _ sel hδη ↦ Filter.Eventually.of_forall fun b _ _ u hu ↦
      hStat.1 p s b (sel b) hδη u hu,
   fun s hs _ _ sel hδη ↦ Filter.Eventually.of_forall fun b _ _ u hu ↦
      hStat.2 p s hs b (sel b) hδη u hu⟩

end JainFirst.Unconditional.CylindricalRegularity.Aligned
