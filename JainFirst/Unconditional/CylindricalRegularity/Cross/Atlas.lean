module

public import JainFirst.Unconditional.CylindricalFredholm.Main
public import JainFirst.Pairwise.MixedStageCobordismRelativeFamilyUniformSections

/-!
# X2: the physical-section atlas of the retained family (incoming profile)

Agent `crx` (5 Dec 2026), package X2 of `research/agents/cyl_regularity/survey/PLAN.md`.

At every proper stage `s` (`edge ∉ s`) and for the retained admissible family `F` at the retained height `a`
(with its compact end hypotheses), one window `(r, η)`, chosen before the Hilbert parameter and before the strip,
carries for **every** strip of every member `F.data k` of the complete incoming carrier the physical-section data
`MixedStageCobordismFamilyPhysicalSections` (ambient frame, geometric end readouts at rate `r`, bounded matrix
derivative, compact tube and, at every weight `0 ≤ δ < η`, an original weighted section with Fredholm derivative),
in the literal embedding charts `lowerEmbedding`/`upperEmbedding`.

This is `exists_mixedStageCobordismRelativeFamilyUniformLabelSections` with exactly the supplier wiring of the
proved `CylindricalFredholm.family_incoming_window` (`CylindricalFredholm/FamilySections.lean:139`): ranges and
Lagrangian embeddings (`--actual-brane-attachment`), the baseline `actualSharedData` with its finite incoming chord
carrier (`selectedHeight_incoming_finite`), zero Hamiltonian of every member, chord transversality
(`retained_incoming_tangent_isCompl`), chord cover by `Family.chordEquiv`, and the closed frozen set
`closure (freeRegion RD W)` (`incoming_chord_protected`, `Family.frozen`).
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Cross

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
local notation "A₀" s:max a:max => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "L₀" a:max profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **X2 (incoming).** One window `(r, η)` before the parameter and the strip; for every member `F.data k` and
every strip of its complete incoming carrier, the physical-section data in the literal embedding charts. -/
theorem incoming_physicalSections (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (s : Finset E) (he : edge ∉ s) (F : ActualFamily W edge hRef upper hUpper s a) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∀ (k : HilbertParameters)
        {input output : HamiltonianChord (F.data k) (L₀ a W.incomingProfile) (L₁ s)}
        (u : Strip (F.data k) input output),
        Nonempty (MixedStageCobordismFamilyPhysicalSections RD
          (lowerEmbedding G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile W.H (-W.C - 2)))
          (upperEmbedding edge hR s) u
          (fun t ↦ mixedStageCobordismRelative_mem_range_of_eq
            (lowerEmbedding G φ edge (P a (∅,false)) (contDiff_cylindricalTestProfile W.H (-W.C - 2)))
            (lowerEmbedding_range G φ edge (P a (∅,false))
              (contDiff_cylindricalTestProfile W.H (-W.C - 2))) (u.atLower t))
          (fun t ↦ mixedStageCobordismRelative_mem_range_of_eq (upperEmbedding edge hR s)
            (upperEmbedding_range edge hR s) (u.atUpper t)) r η) := by
  let hprofile : ContDiff ℝ ∞ W.incomingProfile := contDiff_cylindricalTestProfile W.H (-W.C - 2)
  let j₀ := lowerEmbedding G φ edge (P a (∅,false)) hprofile
  let j₁ := upperEmbedding edge hR s
  have hRange₀ : range j₀ = L₀ a W.incomingProfile :=
    lowerEmbedding_range G φ edge (P a (∅,false)) hprofile
  have hRange₁ : range j₁ = L₁ s := upperEmbedding_range edge hR s
  have hZeroA : ∀ t x, (A₀ s a).hamiltonian (t,x) = 0 := fun t x ↦
    actualSharedData_hamiltonian edge hRef upper hUpper s a (R * horizontalTraceRotation.im) t x
  have : Finite (HamiltonianChord (A₀ s a) (L₀ a W.incomingProfile) (L₁ s)) :=
    selectedHeight_incoming_finite G hRef upper hUpper edge W (Fact.out (p := R < 1 / 8)) a hFinite
      s he
  have hp0 (c : HamiltonianChord (A₀ s a) (L₀ a W.incomingProfile) (L₁ s)) :
      ∃ x, j₀ x = c.val chordStart :=
    Set.mem_range.mp (mixedStageCobordismRelative_mem_range_of_eq (j₀ : _ → _) hRange₀ c.property.1)
  have hq0 (c : HamiltonianChord (A₀ s a) (L₀ a W.incomingProfile) (L₁ s)) :
      ∃ y, j₁ y = c.val chordStart := by
    obtain ⟨y,hy⟩ := Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₁ : _ → _) hRange₁ c.property.2.1)
    exact ⟨y,hy.trans (JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian (A₀ s a) hZeroA c
      chordFinish)⟩
  choose p hp using hp0
  choose q hq using hq0
  have hEndK (c : HamiltonianChord (A₀ s a) (L₀ a W.incomingProfile) (L₁ s)) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) : (t,j₀ (p c)) ∉ closure (freeRegion RD W) := by
    have h := F.incoming_chord_protected 0
      (compactSupport edge (originalMovedLower G hRef upper hUpper a)) (remainingStage edge s)
      ((F.chordEquiv 0 _ _).symm c) ⟨t,ht⟩
    rw [JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian (F.data 0) (F.hamiltonian_zero 0) _
      ⟨t,ht⟩] at h
    rw [hp c]
    exact h
  obtain ⟨r,hr,η,hη,hηr,hFam⟩ :=
    exists_mixedStageCobordismRelativeFamilyUniformLabelSections RD j₀ j₁ (A := A₀ s a)
      hRange₀ hRange₁
      (lowerEmbedding_isLagrangian G φ edge (P a (∅,false)) hprofile)
      (upperEmbedding_isLagrangian edge hR s)
      F.data (fun k t x ↦ F.hamiltonian_zero k t x) p q (fun c ↦ (hp c).trans (hq c).symm)
      (fun c ↦ retained_incoming_tangent_isCompl G φ edge hR W hRef upper hUpper a hEnd s he
        (p c) (q c) ((hp c).trans (hq c).symm))
      (fun k g ↦ ⟨F.chordEquiv k _ _ g,hp _⟩)
      isClosed_closure hEndK
      (fun k z hz ↦ F.frozen k z (Or.inr fun hz' ↦ hz (subset_closure hz')))
  refine ⟨r,hr,η,hη,hηr,?_⟩
  intro k input output u
  exact hFam k u

end JainFirst.Unconditional.CylindricalRegularity.Cross
