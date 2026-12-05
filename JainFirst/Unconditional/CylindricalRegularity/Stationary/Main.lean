module

public import JainFirst.Unconditional.CylindricalRegularity.Interfaces
public import JainFirst.Unconditional.CylindricalRegularity.Stationary.Family
public import JainFirst.Unconditional.CylindricalFredholm.FamilySections
public import JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm
public import JainFirst.Pairwise.HamiltonianImageContinuationData

/-!
# S1: stationary strips of the retained cylindrical members — `StationaryActualRegularity`

Agent `sta` (5 Dec 2026), package S1 of `research/agents/cyl_regularity/survey/PLAN.md`; the frozen statement
`StationaryActualRegularity` of `CylindricalRegularity/Interfaces.lean:303`, proved with no extra hypothesis and for
**every** Hilbert parameter (the residual filter is met by `Filter.Eventually.of_forall`).

* `family_stationary_cap` (generic in the admissible family): for any `NativeCylindricalAdmissible.Family D W base`
  over a zero-H baseline, any literal Lagrangian embedded sides `j₀, j₁` with ranges `L₀, L₁`, finitely many baseline
  chords, transverse intersections and baseline chords avoiding the closure of the free region: one cap below which
  every stationary strip of every member is regular in a realized native chart. (Instance of
  `exists_stationaryRegular_cap`; the inclusion is `cobordismFixedBoundary_fullAmbientInclusion D`.) This is the form
  in which the result survives the planned generalization of the end references (consult 021): only the facts named
  as hypotheses are used.
* `outgoing_stationary_cap`, `incoming_stationary_cap`: the retained families `ActualFamily (bufferedWindow W) …`
  with the outgoing profile at every stage and the incoming profile at proper stages; the suppliers are those of the
  proved `CylindricalFredholm.family_outgoing_window`/`family_incoming_window`.
* `stationaryActualRegularity`: the cap is the minimum over the finitely many stages of both caps.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Stationary

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

local instance stationaryMainExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## Generic admissible family -/

section GenericFamily

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]

local instance : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

variable {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR} {base : StripData (form D)}
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- **S1 for an admissible family (generic).** For an admissible family `F` over a zero-H baseline, literal
Lagrangian embedded sides `j₀, j₁` with ranges `L₀, L₁`, finitely many baseline chords, transverse intersections
of the two sides, and baseline chords avoiding the closure of the free region: one cap `β > 0` such that for every
weight `0 < δ < β`, every stationary strip of every member `F.data b` is regular in a realized native chart. -/
theorem family_stationary_cap (hBase : ∀ t x, base.hamiltonian (t, x) = 0) (F : Family D W base)
    (j₀ : SmoothEmbedding I₀ (Model D) ∞ N₀ (Target D))
    (j₁ : SmoothEmbedding I₁ (Model D) ∞ N₁ (Target D))
    {L₀ L₁ : Set (Target D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (hL₀ : (form_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (form_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    [Finite (HamiltonianChord base L₀ L₁)]
    (hTrans : ∀ p q, j₀ p = j₁ q →
      IsCompl (LinearMap.range (mfderiv I₀ (Model D) j₀ p).toLinearMap)
        (LinearMap.range (mfderiv I₁ (Model D) j₁ q).toLinearMap))
    (hProt : ∀ (c : HamiltonianChord base L₀ L₁) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (t, c.val chordStart) ∉ closure (freeRegion D W)) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → ∀ (b : HilbertParameters)
      {input output : HamiltonianChord (F.data b) L₀ L₁} (u : Strip (F.data b) input output),
      ¬ u.Nonstationary →
      ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
        (cobordismFixedBoundary_embeddingBrane j₁) δ u := by
  classical
  have hZero (k : HilbertParameters) (t : ℝ) (x : Target D) : (F.data k).hamiltonian (t, x) = 0 := by
    rw [F.sameHamiltonian k]
    exact hBase t x
  have hp0 (c : HamiltonianChord base L₀ L₁) : ∃ x, j₀ x = c.val chordStart := by
    have h : c.val chordStart ∈ range j₀ := by
      rw [hRange₀]
      exact c.property.1
    exact h
  have hq0 (c : HamiltonianChord base L₀ L₁) : ∃ y, j₁ y = c.val chordStart := by
    have h : c.val chordFinish ∈ range j₁ := by
      rw [hRange₁]
      exact c.property.2.1
    obtain ⟨y, hy⟩ := h
    exact ⟨y, hy.trans (JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian base hBase c
      chordFinish)⟩
  choose p hp using hp0
  choose q hq using hq0
  exact exists_stationaryRegular_cap (i := cobordismFixedBoundary_fullAmbientInclusion D) (A := base)
    (form_isSymplectic D) (stripData_freezeSmooth_compatible base 0) hL₀ hL₁
    (norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion D) hRange₀ hRange₁ F.data hZero p q
    (fun c ↦ (hp c).trans (hq c).symm) (fun c ↦ hTrans (p c) (q c) ((hp c).trans (hq c).symm))
    (fun k g ↦ ⟨F.chordEquiv k _ _ g, hp _⟩) isClosed_closure
    (fun c t ht ↦ by
      rw [hp c]
      exact hProt c t ht)
    (fun k z hz ↦ F.frozen k z (Or.inr fun hz' ↦ hz (subset_closure hz')))

end GenericFamily

/-! ## The retained cylindrical families -/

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
local notation "A₀" s:max a:max => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "L₀" a:max profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "W'" => bufferedWindow W

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **S1, outgoing profile (retained family, every stage).** One cap; below it every stationary strip of every
member of the retained family `F` of stage `s` is regular in a realized native chart with the two literal embedding
branes. -/
theorem outgoing_stationary_cap (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (s : Finset E) (F : ActualFamily W' edge hRef upper hUpper s a) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → ∀ (b : HilbertParameters)
      {input output : HamiltonianChord (F.data b) (L₀ a (W').outgoingProfile) (L₁ s)}
      (u : Strip (F.data b) input output), ¬ u.Nonstationary →
      ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane
          (lowerEmbedding G φ edge (P a (∅,false))
            (contDiff_cylindricalTestProfile (W').H ((W').C + 1))))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u := by
  have : Finite (HamiltonianChord (A₀ s a) (L₀ a (W').outgoingProfile) (L₁ s)) :=
    selectedHeight_outgoing_finite G hRef upper hUpper edge W' (Fact.out (p := R < 1 / 8)) a hFinite s
  exact family_stationary_cap
    (actualSharedData_hamiltonian edge hRef upper hUpper s a (R * horizontalTraceRotation.im)) F
    (lowerEmbedding G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P a (∅,false))
      (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
    (upperEmbedding_range edge hR s)
    (lowerEmbedding_isLagrangian G φ edge (P a (∅,false))
      (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
    (upperEmbedding_isLagrangian edge hR s)
    (fun p q h ↦ retained_outgoing_tangent_isCompl G φ edge hR W' hRef upper hUpper a hEnd s p q h)
    (fun c t ht ↦ by
      have h := F.outgoing_chord_protected 0
        (compactSupport edge (originalMovedLower G hRef upper hUpper a)) (remainingStage edge s)
        ((F.chordEquiv 0 _ _).symm c) ⟨t, ht⟩
      rw [JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian (F.data 0) (F.hamiltonian_zero 0) _
        ⟨t, ht⟩] at h
      exact h)

/-- **S1, incoming profile (retained family, proper stage).** One cap; below it every stationary strip of every
member of the retained family `F` of a proper stage `s` is regular in a realized native chart with the two literal
embedding branes. -/
theorem incoming_stationary_cap (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (s : Finset E) (he : edge ∉ s) (F : ActualFamily W' edge hRef upper hUpper s a) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → ∀ (b : HilbertParameters)
      {input output : HamiltonianChord (F.data b) (L₀ a (W').incomingProfile) (L₁ s)}
      (u : Strip (F.data b) input output), ¬ u.Nonstationary →
      ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane
          (lowerEmbedding G φ edge (P a (∅,false))
            (contDiff_cylindricalTestProfile (W').H (-(W').C - 2))))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u := by
  have : Finite (HamiltonianChord (A₀ s a) (L₀ a (W').incomingProfile) (L₁ s)) :=
    selectedHeight_incoming_finite G hRef upper hUpper edge W' (Fact.out (p := R < 1 / 8)) a hFinite
      s he
  exact family_stationary_cap
    (actualSharedData_hamiltonian edge hRef upper hUpper s a (R * horizontalTraceRotation.im)) F
    (lowerEmbedding G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P a (∅,false))
      (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
    (upperEmbedding_range edge hR s)
    (lowerEmbedding_isLagrangian G φ edge (P a (∅,false))
      (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
    (upperEmbedding_isLagrangian edge hR s)
    (fun p q h ↦ retained_incoming_tangent_isCompl G φ edge hR W' hRef upper hUpper a hEnd s he p q h)
    (fun c t ht ↦ by
      have h := F.incoming_chord_protected 0
        (compactSupport edge (originalMovedLower G hRef upper hUpper a)) (remainingStage edge s)
        ((F.chordEquiv 0 _ _).symm c) ⟨t, ht⟩
      rw [JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian (F.data 0) (F.hamiltonian_zero 0) _
        ⟨t, ht⟩] at h
      exact h)

/-- **`StationaryActualRegularity` (the frozen sub-package S1 of `cylindrical-test-curves--all-strip-regularity`).**
For the retained height and the retained admissible families on the buffered window: a cap `β > 0`, and for every
weight `0 < δ < β`, at every stage (outgoing profile) and every proper stage (incoming profile), every stationary
strip of `(Fam s).data b` is regular in a realized native chart with the two literal embedding branes — for every
parameter `b`, hence for residually many. -/
theorem stationaryActualRegularity : StationaryActualRegularity G φ edge hRef upper hUpper hR W := by
  classical
  intro a hEnd hFinite Fam
  choose βo hβo hreso using fun s : Finset E ↦
    outgoing_stationary_cap G φ edge hRef upper hUpper hR W a hEnd hFinite s (Fam s)
  let ProperStage := {s : Finset E // edge ∉ s}
  have : Nonempty ProperStage := ⟨⟨∅, Finset.notMem_empty edge⟩⟩
  choose βi hβi hresi using fun t : ProperStage ↦
    incoming_stationary_cap G φ edge hRef upper hUpper hR W a hEnd hFinite t.val t.property (Fam t.val)
  let β₁ := Finset.univ.inf' (Finset.univ_nonempty (α := Finset E)) βo
  let β₂ := Finset.univ.inf' (Finset.univ_nonempty (α := ProperStage)) βi
  have hβ₁ : 0 < β₁ := (Finset.lt_inf'_iff _).2 fun s _ ↦ hβo s
  have hβ₂ : 0 < β₂ := (Finset.lt_inf'_iff _).2 fun t _ ↦ hβi t
  refine ⟨min β₁ β₂, lt_min hβ₁ hβ₂, fun δ hδ hδβ ↦ ⟨?_, ?_⟩⟩
  · intro s _
    refine Filter.Eventually.of_forall fun b ↦ ?_
    intro input output u hu
    exact hreso s δ hδ
      (hδβ.trans_le ((min_le_left _ _).trans (Finset.inf'_le βo (Finset.mem_univ s)))) b u hu
  · intro s hs
    refine Filter.Eventually.of_forall fun b ↦ ?_
    intro input output u hu
    exact hresi ⟨s, hs⟩ δ hδ
      (hδβ.trans_le ((min_le_right _ _).trans (Finset.inf'_le βi (Finset.mem_univ _)))) b u hu

end JainFirst.Unconditional.CylindricalRegularity.Stationary
