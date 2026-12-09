module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.Generic
public import JainFirst.Pairwise.CylindricalGraphFredholmTransversality
public import JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight

/-!
# FJ-seed: `SeedJointFredholm` (agent `dfj`)

Brief: `research/agents/cyl_end_data/BRIEF_DIAGONAL_PROOF.md` (package FJ-seed). The frozen statement is
`SeedJointFredholm` (`Diagonal/Interfaces.lean`), the seed instance of `EndsJointFredholm` (with the profile restriction
`profile = outgoing ∨ (profile = incoming ∧ edge ∉ s)`).

* `endsJointFredholm_of_stageWindows` (any end data `ends : Λ → …`, any families `Fam p s` over `endsSharedData`): if
  every stage has an outgoing window and every proper stage an incoming window, each uniform in `(p, b)` and the
  strip, then `EndsJointFredholm` holds with the minimum over the finitely many stages. For the members this reduces
  `MemberJointFredholm` to the per-stage windows joint over `(p, b)` (re-typed `all-strip-fredholm`).
* `outgoing_productFrameFredholm`, `incoming_productFrameFredholm`: the windows for one retained family
  `ActualFamily (bufferedWindow W) … s a` — `Fredholm.family_productFrameFredholm` with the suppliers of
  `CylindricalFredholm.family_outgoing_window`/`family_incoming_window` (ranges and Lagrangian embeddings
  `lowerEmbedding_*`, `upperEmbedding_*`; finite baseline chords `selectedHeight_{outgoing,incoming}_finite`;
  transversality `retained_{outgoing,incoming}_tangent_isCompl`; protection `ActualFamily.{outgoing,incoming}_chord_protected`).
* `seedJointFredholm : SeedJointFredholm …` — the instance `Λ = Unit`, `ends = fun _ ↦ P a`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalRegularity.Diagonal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local instance fredholmSeedFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance fredholmSeedVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance fredholmSeedSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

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
local notation "σF" => sphereProductForm (Dart E)

local instance fredholmSeedRestManifold : IsManifold (sphereProductModel RD) ∞ (RD → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : RD ↦ 𝓡 2) (M := fun _ : RD ↦ UnitSphere)

local instance fredholmSeedTraceCharted : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance fredholmSeedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-! ## Joint window from per-stage windows (any end data) -/

/-- **`EndsJointFredholm` from per-stage windows.** For any end data `ends` and families `Fam p s` over
`endsSharedData`: if every stage `s` has an outgoing window and every proper stage an incoming window, each chosen
before `(p, b)` and the strip, then one window (the minimum over the finitely many stages) works for both profiles. -/
theorem endsJointFredholm_of_stageWindows (a : Dart E → Vec3) {Λ : Type}
    (ends : Λ → Finset E × Bool → StripData σF)
    (Fam : ∀ (p : Λ) (s : Finset E),
      Family RD W' (endsSharedData edge hRef upper hUpper a (ends p) s (R * horizontalTraceRotation.im)))
    (hOut : ∀ s : Finset E, ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < η → ∀ (p : Λ) (b : HilbertParameters)
      {input output : HamiltonianChord ((Fam p s).data b) (L₀ a (W').outgoingProfile) (L₁ s)}
      (u : Strip ((Fam p s).data b) input output),
      ProductFrameFredholmAt RD ((Fam p s).data b)
        (lowerEmbedding G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
        (upperEmbedding_range edge hR s) u δ)
    (hIn : ∀ s : Finset E, edge ∉ s → ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < η → ∀ (p : Λ)
      (b : HilbertParameters)
      {input output : HamiltonianChord ((Fam p s).data b) (L₀ a (W').incomingProfile) (L₁ s)}
      (u : Strip ((Fam p s).data b) input output),
      ProductFrameFredholmAt RD ((Fam p s).data b)
        (lowerEmbedding G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
        (upperEmbedding_range edge hR s) u δ) :
    EndsJointFredholm G φ edge hRef upper hUpper hR W a ends Fam := by
  classical
  choose ηo hηo hreso using hOut
  let ProperStage := {s : Finset E // edge ∉ s}
  have : Nonempty ProperStage := ⟨⟨∅, Finset.notMem_empty edge⟩⟩
  choose ηi hηi hresi using fun t : ProperStage ↦ hIn t.val t.property
  let η₁ := Finset.univ.inf' (Finset.univ_nonempty (α := Finset E)) ηo
  let η₂ := Finset.univ.inf' (Finset.univ_nonempty (α := ProperStage)) ηi
  have hη₁ : 0 < η₁ := (Finset.lt_inf'_iff _).2 fun s _ ↦ hηo s
  have hη₂ : 0 < η₂ := (Finset.lt_inf'_iff _).2 fun t _ ↦ hηi t
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  intro δ hδ hδη p s b profile hprofile hprof input output u
  rcases hprof with h | ⟨h, hs⟩
  · subst h
    exact hreso s δ hδ
      (hδη.trans_le ((min_le_left _ _).trans (Finset.inf'_le ηo (Finset.mem_univ s)))) p b u
  · subst h
    exact hresi ⟨s, hs⟩ δ hδ
      (hδη.trans_le ((min_le_right _ _).trans (Finset.inf'_le ηi (Finset.mem_univ _)))) p b u

/-! ## The windows of one retained family -/

/-- **Outgoing window of one retained family (every stage).** One window; below it every strip of every member
of the retained family `F` of stage `s`, outgoing profile, has the product-frame Fredholm property. -/
theorem outgoing_productFrameFredholm (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (s : Finset E) (F : ActualFamily W' edge hRef upper hUpper s a) :
    ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < η → ∀ (b : HilbertParameters)
      {input output : HamiltonianChord (F.data b) (L₀ a (W').outgoingProfile) (L₁ s)}
      (u : Strip (F.data b) input output),
      ProductFrameFredholmAt RD (F.data b)
        (lowerEmbedding G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
        (upperEmbedding_range edge hR s) u δ := by
  have : Finite (HamiltonianChord (A₀ s a)
      (cobordismFixedBoundaryLower (cylindricalTestProfile (W').H ((W').C + 1))
        (compactSupport edge (chordFinalLower (P a (∅,false)) G.vertexConstraint))) (L₁ s)) :=
    selectedHeight_outgoing_finite G hRef upper hUpper edge W' (Fact.out (p := R < 1 / 8)) a hFinite s
  exact family_productFrameFredholm
    (actualSharedData_hamiltonian edge hRef upper hUpper s a (R * horizontalTraceRotation.im)) F
    (lowerEmbedding G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
    (upperEmbedding_range edge hR s)
    (lowerEmbedding_isLagrangian G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
    (upperEmbedding_isLagrangian edge hR s)
    (fun p q h ↦ retained_outgoing_tangent_isCompl G φ edge hR W' hRef upper hUpper a hEnd s p q h)
    (fun c t ht ↦ by
      have h := F.outgoing_chord_protected 0
        (compactSupport edge (originalMovedLower G hRef upper hUpper a)) (remainingStage edge s)
        ((F.chordEquiv 0 _ _).symm c) ⟨t, ht⟩
      rw [JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian (F.data 0) (F.hamiltonian_zero 0) _
        ⟨t, ht⟩] at h
      exact h)

/-- **Incoming window of one retained family (proper stage).** One window; below it every strip of every member
of the retained family `F` of a proper stage `s`, incoming profile, has the product-frame Fredholm property. -/
theorem incoming_productFrameFredholm (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (s : Finset E) (he : edge ∉ s) (F : ActualFamily W' edge hRef upper hUpper s a) :
    ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < η → ∀ (b : HilbertParameters)
      {input output : HamiltonianChord (F.data b) (L₀ a (W').incomingProfile) (L₁ s)}
      (u : Strip (F.data b) input output),
      ProductFrameFredholmAt RD (F.data b)
        (lowerEmbedding G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
        (upperEmbedding_range edge hR s) u δ := by
  have : Finite (HamiltonianChord (A₀ s a)
      (cobordismFixedBoundaryLower (cylindricalTestProfile (W').H (-(W').C - 2))
        (compactSupport edge (chordFinalLower (P a (∅,false)) G.vertexConstraint))) (L₁ s)) :=
    selectedHeight_incoming_finite G hRef upper hUpper edge W' (Fact.out (p := R < 1 / 8)) a hFinite
      s he
  exact family_productFrameFredholm
    (actualSharedData_hamiltonian edge hRef upper hUpper s a (R * horizontalTraceRotation.im)) F
    (lowerEmbedding G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
    (upperEmbedding_range edge hR s)
    (lowerEmbedding_isLagrangian G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
    (upperEmbedding_isLagrangian edge hR s)
    (fun p q h ↦ retained_incoming_tangent_isCompl G φ edge hR W' hRef upper hUpper a hEnd s he p q h)
    (fun c t ht ↦ by
      have h := F.incoming_chord_protected 0
        (compactSupport edge (originalMovedLower G hRef upper hUpper a)) (remainingStage edge s)
        ((F.chordEquiv 0 _ _).symm c) ⟨t, ht⟩
      rw [JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian (F.data 0) (F.hamiltonian_zero 0) _
        ⟨t, ht⟩] at h
      exact h)

/-! ## The seed -/

/-- **`SeedJointFredholm` (package FJ-seed).** For the Cayley seed families over `P a`: one window, chosen after the
families and before `b` and the strip, below which every strip of every member — outgoing profile at every stage,
incoming profile at the proper stages — has the product-frame Fredholm property in every certified frame. -/
theorem seedJointFredholm : SeedJointFredholm G φ edge hRef upper hUpper hR W := by
  intro a hEnd hFinite Fam
  refine endsJointFredholm_of_stageWindows G φ edge hRef upper hUpper hR W a (Λ := Unit)
    (fun _ ↦ P a) (fun _ s ↦ Fam s) (fun s ↦ ?_) (fun s hs ↦ ?_)
  · obtain ⟨η, hη, h⟩ :=
      outgoing_productFrameFredholm G φ edge hRef upper hUpper hR W a hEnd hFinite s (Fam s)
    exact ⟨η, hη, fun δ hδ hδη _ b _ _ u ↦ h δ hδ hδη b u⟩
  · obtain ⟨η, hη, h⟩ :=
      incoming_productFrameFredholm G φ edge hRef upper hUpper hR W a hEnd hFinite s hs (Fam s)
    exact ⟨η, hη, fun δ hδ hδη _ b _ _ u ↦ h δ hδ hδη b u⟩

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm
