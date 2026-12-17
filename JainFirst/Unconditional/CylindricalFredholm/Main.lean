module

public import JainFirst.Unconditional.CylindricalFredholm.FamilySections
public import JainFirst.Pairwise.CylindricalGraphFredholmWeight
public import JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# Main theorems of the provable part of `cylindrical-test-curves--all-strip-fredholm`

The frozen statements of `CylindricalFredholm/Statements.lean`, proved with no extra hypothesis:

* `familyOrdinarySections : FamilyOrdinarySections …` (Part A);
* `familyCountCap : FamilyCountCap …` (Part A', cap form);
* `familyJointCountSpectralWeight : FamilyJointCountSpectralWeight …` (Part A', selection form);
* `FamilySelection` (the `CrossBlock` consumer shape on every member `F.data b`, same `r η` for every
  `b`): `familySelection_of_window`, `familySelection_exists`, `familyJointCountSpectralSelection`.

Non-vacuity: `familyCountWindow_zero` (at parameter `0` a family window is the proved baseline
`CylindricalGraphFredholm.ordinaryCountWindow` at every `δ < η`) and
`exists_retained_family_windows` (the retained height of `exists_selectedHeight_all_finite` and actual
admissible families from `exists_actualFamily` carry the windows).

The moving-boundary comparison and homotopy strips (Part B of the survey) are not asserted.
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
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **Part A.** The frozen statement `FamilyOrdinarySections`, with no further hypothesis. -/
theorem familyOrdinarySections : FamilyOrdinarySections G φ edge hRef upper hUpper hR W := by
  intro a hEnd hFinite s F
  exact ⟨family_outgoing_window G φ edge hRef upper hUpper hR W a hEnd hFinite s F,
    fun he ↦ family_incoming_window G φ edge hRef upper hUpper hR W a hEnd hFinite s he F⟩

/-- **Part A' (cap form).** The frozen statement `FamilyCountCap`: the minimum of the finitely many
family-window bounds `η` (outgoing at every stage, incoming at every proper stage). -/
theorem familyCountCap : FamilyCountCap G φ edge hRef upper hUpper hR W := by
  classical
  intro a hEnd hFinite Fam
  choose rout hrout ηout hηout hout using
    (fun s : Finset E ↦ family_outgoing_window G φ edge hRef upper hUpper hR W a hEnd hFinite s
      (Fam s))
  let ProperStage := {s : Finset E // edge ∉ s}
  let : Nonempty ProperStage := ⟨⟨∅, Finset.notMem_empty edge⟩⟩
  choose rin hrin ηin hηin hin using
    (fun s : ProperStage ↦ family_incoming_window G φ edge hRef upper hUpper hR W a hEnd hFinite
      s.val s.property (Fam s.val))
  let capOut := Finset.univ.inf' (Finset.univ_nonempty (α := Finset E)) ηout
  let capIn := Finset.univ.inf' (Finset.univ_nonempty (α := ProperStage)) ηin
  have hOut : 0 < capOut := (Finset.lt_inf'_iff _).2 fun s _ ↦ hηout s
  have hIn : 0 < capIn := (Finset.lt_inf'_iff _).2 fun s _ ↦ hηin s
  refine ⟨min capOut capIn, lt_min hOut hIn, fun δ _ hδ ↦ ⟨fun s ↦ ?_, fun s he ↦ ?_⟩⟩
  · exact ⟨rout s, hrout s, ηout s, hηout s,
      (hδ.trans_le (min_le_left _ _)).trans_le (Finset.inf'_le ηout (Finset.mem_univ s)),
      (hout s).1, (hout s).2⟩
  · let t : ProperStage := ⟨s, he⟩
    exact ⟨rin t, hrin t, ηin t, hηin t,
      (hδ.trans_le (min_le_right _ _)).trans_le (Finset.inf'_le ηin (Finset.mem_univ t)),
      (hin t).1, (hin t).2⟩

/-- **Part A' (selection form).** The frozen statement `FamilyJointCountSpectralWeight`: one initial
weight below the compact spectral cap of `nativeTraceEnds_uniform_spectralWeight_of_retainedFamily_endpoints`
and below the family cap `familyCountCap`. -/
theorem familyJointCountSpectralWeight :
    FamilyJointCountSpectralWeight G φ edge hRef upper hUpper hR W := by
  intro a hEnd hFinite Fam
  obtain ⟨δ₀, hδ₀, gap, hgap⟩ :=
    nativeTraceEnds_uniform_spectralWeight_of_retainedFamily_endpoints G φ hR
      (Fact.out (p := R < 1 / 8)) edge (P a) hEnd hFinite
  obtain ⟨β, hβ, hcap⟩ := familyCountCap G φ edge hRef upper hUpper hR W a hEnd hFinite Fam
  have hcap0 : 0 < min δ₀ β := lt_min hδ₀ hβ
  let δ := min δ₀ β / 2
  have hδ : 0 < δ := half_pos hcap0
  have hδcap : δ < min δ₀ β := half_lt_self hcap0
  have hδbase : δ < δ₀ := hδcap.trans_le (min_le_left _ _)
  have hδβ : δ < β := hδcap.trans_le (min_le_right _ _)
  obtain ⟨hOut, hIn⟩ := hcap δ hδ hδβ
  refine ⟨δ, hδ, gap, ?_, hOut, hIn⟩
  intro i g
  exact ⟨⟨hδ, hδbase.trans (hgap i g).1.2⟩, (hgap i g).2⟩

/-- **Selection.** A family window gives the `CrossBlock` selection
(`MixedStageCobordismRelativeUniformFamilySelection`) on every member `F.data b`, with the same
`r η` for every `b` (the frozen `FamilySelection`). -/
theorem familySelection_of_window (a : Dart E → Vec3) {profile : ℝ → ℝ}
    (hprofile : ContDiff ℝ ∞ profile) (s : Finset E)
    (F : ActualFamily W edge hRef upper hUpper s a) {r η : ℝ}
    (h : FamilyCountWindow G φ edge hRef upper hUpper hR W a hprofile s F r η) :
    FamilySelection G φ edge hRef upper hUpper hR W a hprofile s F r η := by
  intro b
  exact ⟨fun {_ _} u ↦ Classical.choice (h b u)⟩

/-- **Selection, existence.** Under the binders of `FamilyOrdinarySections`, every retained family
has outgoing selections (every stage) and incoming selections (proper stages) on all its members in
one window. -/
theorem familySelection_exists (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (s : Finset E) (F : ActualFamily W edge hRef upper hUpper s a) :
    (∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      FamilySelection G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile W.H (W.C + 1)) s F r η) ∧
    (edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      FamilySelection G φ edge hRef upper hUpper hR W a
        (contDiff_cylindricalTestProfile W.H (-W.C - 2)) s F r η) := by
  obtain ⟨hOut, hIn⟩ := familyOrdinarySections G φ edge hRef upper hUpper hR W a hEnd hFinite s F
  obtain ⟨r, hr, η, hη, hηr, hW⟩ := hOut
  refine ⟨⟨r, hr, η, hη, hηr,
    familySelection_of_window G φ edge hRef upper hUpper hR W a _ s F hW⟩, fun he ↦ ?_⟩
  obtain ⟨r', hr', η', hη', hηr', hW'⟩ := hIn he
  exact ⟨r', hr', η', hη', hηr', familySelection_of_window G φ edge hRef upper hUpper hR W a _ s F hW'⟩

/-- **Selection with the initial weight.** One initial `δ` with the compact spectral realizations and,
for retained families fixed before the weight, family selections on all members in windows containing
`δ` (outgoing: all stages; incoming: proper stages). -/
theorem familyJointCountSpectralSelection (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (Fam : ∀ s : Finset E, ActualFamily W edge hRef upper hUpper s a) :
    ∃ δ > (0 : ℝ), ∃ gap : ∀ i : Finset E × Bool,
        nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (P a i) i → ℝ,
      (∀ i g, NativeInterface.AdmissibleWeight δ (gap i g) ∧
        EndSpectralRealization (P a i) B₀
          (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
          (chordFlow (P a i) 0) g (gap i g)) ∧
      (∀ s : Finset E, ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
        FamilySelection G φ edge hRef upper hUpper hR W a
          (contDiff_cylindricalTestProfile W.H (W.C + 1)) s (Fam s) r η) ∧
      (∀ s : Finset E, edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
        FamilySelection G φ edge hRef upper hUpper hR W a
          (contDiff_cylindricalTestProfile W.H (-W.C - 2)) s (Fam s) r η) := by
  obtain ⟨δ, hδ, gap, hgap, hOut, hIn⟩ :=
    familyJointCountSpectralWeight G φ edge hRef upper hUpper hR W a hEnd hFinite Fam
  refine ⟨δ, hδ, gap, hgap, fun s ↦ ?_, fun s he ↦ ?_⟩
  · obtain ⟨r, hr, η, hη, hδη, hηr, hW⟩ := hOut s
    exact ⟨r, hr, η, hη, hδη, hηr,
      familySelection_of_window G φ edge hRef upper hUpper hR W a _ s (Fam s) hW⟩
  · obtain ⟨r, hr, η, hη, hδη, hηr, hW⟩ := hIn s he
    exact ⟨r, hr, η, hη, hδη, hηr,
      familySelection_of_window G φ edge hRef upper hUpper hR W a _ s (Fam s) hW⟩

/-- **Non-vacuity (parameter zero).** At the Hilbert parameter `0` the family member is the baseline
`actualSharedData` (`Family.data_zero`), and a family window is the proved baseline window
`CylindricalGraphFredholm.ordinaryCountWindow` for every weight below `η`. -/
theorem familyCountWindow_zero (a : Dart E → Vec3) {profile : ℝ → ℝ}
    (hprofile : ContDiff ℝ ∞ profile) (s : Finset E)
    (F : ActualFamily W edge hRef upper hUpper s a) {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hηr : η ≤ r) (h : FamilyCountWindow G φ edge hRef upper hUpper hR W a hprofile s F r η)
    {δ : ℝ} (hδ : δ < η) :
    ordinaryCountWindow G φ edge hRef upper hUpper hR a hprofile s δ := by
  refine ⟨r, hr, η, hη, hδ, hηr, ?_⟩
  have key : ∀ B : StripData (JainFirst.Pairwise.NativeCylindricalAdmissible.form RD), F.data 0 = B →
      ∀ {input output : HamiltonianChord B
          (cobordismFixedBoundaryLower profile
            (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
          (cobordismFixedBoundaryUpper hR (remainingStage edge s))}
        (u : Strip B input output),
        Nonempty (MixedStageCobordismRelativeUniformStripFamily RD
          (lowerEmbedding G φ edge (P a (∅,false)) hprofile) (upperEmbedding edge hR s) u
          (fun t ↦ mixedStageCobordismRelative_mem_range_of_eq
            (lowerEmbedding G φ edge (P a (∅,false)) hprofile)
            (lowerEmbedding_range G φ edge (P a (∅,false)) hprofile) (u.atLower t))
          (fun t ↦ mixedStageCobordismRelative_mem_range_of_eq (upperEmbedding edge hR s)
            (upperEmbedding_range edge hR s) (u.atUpper t)) r η) := by
    rintro B rfl input output u
    exact h 0 u
  intro input output u
  exact key _ F.data_zero u

/-- **Non-vacuity (actual data).** For the retained height of the proved selector
`exists_selectedHeight_all_finite` and actual admissible families from `exists_actualFamily`, the family
windows exist; no hypothesis beyond the ambient data. -/
theorem exists_retained_family_windows :
    ∃ a : Dart E → Vec3, ∃ Fam : ∀ s : Finset E, ActualFamily W edge hRef upper hUpper s a,
      (∀ s : Finset E, ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
        FamilyCountWindow G φ edge hRef upper hUpper hR W a
          (contDiff_cylindricalTestProfile W.H (W.C + 1)) s (Fam s) r η) ∧
      (∀ s : Finset E, edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
        FamilyCountWindow G φ edge hRef upper hUpper hR W a
          (contDiff_cylindricalTestProfile W.H (-W.C - 2)) s (Fam s) r η) := by
  obtain ⟨a, hEnd, hFinite, -, -⟩ :=
    exists_selectedHeight_all_finite G hRef upper hUpper edge W φ (Fact.out (p := R < 1 / 8))
  let Fam : ∀ s : Finset E, ActualFamily W edge hRef upper hUpper s a := fun s ↦
    Classical.choice (exists_actualFamily W edge hRef upper hUpper s a)
  exact ⟨a, Fam,
    fun s ↦ (familyOrdinarySections G φ edge hRef upper hUpper hR W a hEnd hFinite s (Fam s)).1,
    fun s he ↦ (familyOrdinarySections G φ edge hRef upper hUpper hR W a hEnd hFinite s (Fam s)).2 he⟩

end JainFirst.Unconditional.CylindricalFredholm
