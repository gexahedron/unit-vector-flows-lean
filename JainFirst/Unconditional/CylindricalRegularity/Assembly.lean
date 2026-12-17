module

public import JainFirst.Unconditional.CylindricalRegularity.Interfaces
public import JainFirst.Unconditional.CylindricalFredholm.Main

/-!
# Checked assembly for `cylindrical-test-curves--all-strip-regularity`

Survey `csr` (5 Dec 2026). The closing statement `AllStripRegularity` is proved from the three package
statements of `Interfaces.lean`; nothing else is assumed.

* `StripClass.mem_partition`: every strip is cross, stationary or nonstationary equal-end.
* `residualClassRegular_all_of_parts`, `residualAllStripsRegular_of_all`: the residual sets of the three
  classes intersect to the consumer shape `CrossBlock.AllStripsRegular`.
* `allStripRegularity_of_packages : CrossRegularity → StationaryRegularity → DiagonalRegularity →
  AllStripRegularity` (the cap is the minimum of the three caps).
* Consumer fits: `exists_regular_member` (one parameter `b` regular for both profiles of a proper stage)
  and `residual_regular_of_windows` (the selections are the ones of
  `CylindricalFredholm.familySelection_of_window`, so the windows of the proved Fredholm action feed this one).

* Sub-packages: `classRegularity_of_actual` (realized-chart regularity of a class plus the bridge
  `SelectionConjugacy`), `crossRegularity_of_actual`, `stationaryRegularity_of_actual`,
  `diagonalRegularity_of_endData` (`EndDataRegularity` + `DiagonalTransfer` + bridge) and
  `allStripRegularity_of_subpackages`.

Of the three packages only `CrossRegularity` (and, with more work, `StationaryRegularity`) is provable from
proved nodes; `DiagonalRegularity` is the open obligation: its input `EndDataRegularity` is supplied by no
proved node (plan, section "Verdict").
-/

@[expose] public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity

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

section Classes

variable {F K N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] {IN : ModelWithCorners ℝ F K}
  [MetricSpace N] [ChartedSpace K N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm
    (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) IN)
    (CobordismFixedBoundaryAmbient N)}
  {A : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient N)}

/-- **Partition.** Every strip is cross, stationary, or nonstationary with equal planar ends. -/
theorem StripClass.mem_partition {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) :
    StripClass.cross.mem u ∨ StripClass.stationary.mem u ∨ StripClass.diagonal.mem u := by
  by_cases h : SamePlanarEnd u
  · by_cases hn : u.Nonstationary
    · exact Or.inr (Or.inr ⟨h, hn⟩)
    · exact Or.inr (Or.inl hn)
  · exact Or.inl h

end Classes

/-- Three caps give one cap (their minimum). -/
theorem Capped.and₃ {Q₁ Q₂ Q₃ : ℝ → Prop} (h₁ : Capped Q₁) (h₂ : Capped Q₂) (h₃ : Capped Q₃) :
    Capped fun δ ↦ Q₁ δ ∧ Q₂ δ ∧ Q₃ δ := by
  obtain ⟨β₁, hβ₁, k₁⟩ := h₁
  obtain ⟨β₂, hβ₂, k₂⟩ := h₂
  obtain ⟨β₃, hβ₃, k₃⟩ := h₃
  refine ⟨min β₁ (min β₂ β₃), lt_min hβ₁ (lt_min hβ₂ hβ₃), fun δ hδ hδβ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact k₁ δ hδ (lt_of_lt_of_le hδβ (min_le_left _ _))
  · exact k₂ δ hδ (lt_of_lt_of_le hδβ ((min_le_right _ _).trans (min_le_left _ _)))
  · exact k₃ δ hδ (lt_of_lt_of_le hδβ ((min_le_right _ _).trans (min_le_right _ _)))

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
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "P" => originalHeightData hRef upper hUpper
local notation "L₀" a:max profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "W'" => bufferedWindow W

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The residual sets of the three classes intersect to a residual set on which every strip is regular. -/
theorem residualClassRegular_all_of_parts (a : Dart E → Vec3) {profile : ℝ → ℝ}
    (hprofile : ContDiff ℝ ∞ profile)
    (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a) (δ : ℝ)
    (stages : Finset E → Prop)
    (hX : ResidualClassRegular G φ edge hRef upper hUpper hR W a hprofile Fam δ stages .cross)
    (hS : ResidualClassRegular G φ edge hRef upper hUpper hR W a hprofile Fam δ stages .stationary)
    (hD : ResidualClassRegular G φ edge hRef upper hUpper hR W a hprofile Fam δ stages .diagonal) :
    ResidualClassRegular G φ edge hRef upper hUpper hR W a hprofile Fam δ stages .all := by
  intro s hs r η sel hδη
  filter_upwards [hX s hs sel hδη, hS s hs sel hδη, hD s hs sel hδη] with b hx hst hd
  intro input output u _
  rcases StripClass.mem_partition u with h | h | h
  · exact hx u h
  · exact hst u h
  · exact hd u h

/-- The class of all strips gives the consumer shape `CrossBlock.AllStripsRegular`. -/
theorem residualAllStripsRegular_of_all (a : Dart E → Vec3) {profile : ℝ → ℝ}
    (hprofile : ContDiff ℝ ∞ profile)
    (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a) {δ : ℝ} (hδ : 0 < δ)
    (stages : Finset E → Prop)
    (h : ResidualClassRegular G φ edge hRef upper hUpper hR W a hprofile Fam δ stages .all) :
    ResidualAllStripsRegular G φ edge hRef upper hUpper hR W a hprofile Fam δ stages := by
  intro s hs r η sel hδη
  filter_upwards [h s hs sel hδη] with b hb
  exact ⟨hδ, hδη, fun u ↦ hb u trivial⟩

/-- **Checked assembly.** The three package statements give the action. -/
theorem allStripRegularity_of_packages
    (hX : CrossRegularity G φ edge hRef upper hUpper hR W)
    (hS : StationaryRegularity G φ edge hRef upper hUpper hR W)
    (hD : DiagonalRegularity G φ edge hRef upper hUpper hR W) :
    AllStripRegularity G φ edge hRef upper hUpper hR W := by
  intro a hEnd hFinite Fam
  obtain ⟨β, hβ, hall⟩ := Capped.and₃ (hX a hEnd hFinite Fam) (hS a hEnd hFinite Fam)
    (hD a hEnd hFinite Fam)
  refine ⟨β, hβ, fun δ hδ hδβ ↦ ?_⟩
  obtain ⟨⟨hX₁, hX₂⟩, ⟨hS₁, hS₂⟩, ⟨hD₁, hD₂⟩⟩ := hall δ hδ hδβ
  exact ⟨residualAllStripsRegular_of_all G φ edge hRef upper hUpper hR W a _ Fam hδ _
      (residualClassRegular_all_of_parts G φ edge hRef upper hUpper hR W a _ Fam δ _ hX₁ hS₁ hD₁),
    residualAllStripsRegular_of_all G φ edge hRef upper hUpper hR W a _ Fam hδ _
      (residualClassRegular_all_of_parts G φ edge hRef upper hUpper hR W a _ Fam δ _ hX₂ hS₂ hD₂)⟩

/-- **Consumer fit: one regular datum per proper stage.** Under the action, below its cap, for a proper
stage `s` and selections of both profiles in windows containing `δ`, one parameter `b` makes the single
datum `(Fam s).data b` satisfy `CrossBlock.AllStripsRegular` for both profiles (a residual set of a
complete space is nonempty). -/
theorem exists_regular_member (hAct : AllStripRegularity G φ edge hRef upper hUpper hR W)
    (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := nativeVertexModel V) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → ∀ s : Finset E, edge ∉ s →
      ∀ {r η r' η' : ℝ}
        (selOut : MemberSelections G φ edge hRef upper hUpper hR W a
          (contDiff_cylindricalTestProfile (W').H ((W').C + 1)) s (Fam s) r η)
        (selIn : MemberSelections G φ edge hRef upper hUpper hR W a
          (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)) s (Fam s) r' η'),
        δ < η → δ < η' → ∃ b : HilbertParameters,
          CrossBlock.AllStripsRegular RD
            (lowerEmbedding G φ edge (P a (∅,false))
              (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
            (upperEmbedding edge hR s)
            (lowerEmbedding_range G φ edge (P a (∅,false))
              (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
            (upperEmbedding_range edge hR s) (selOut b) δ ∧
          CrossBlock.AllStripsRegular RD
            (lowerEmbedding G φ edge (P a (∅,false))
              (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
            (upperEmbedding edge hR s)
            (lowerEmbedding_range G φ edge (P a (∅,false))
              (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)))
            (upperEmbedding_range edge hR s) (selIn b) δ := by
  obtain ⟨β, hβ, h⟩ := hAct a hEnd hFinite Fam
  refine ⟨β, hβ, fun δ hδ hδβ s hs r η r' η' selOut selIn hη hη' ↦ ?_⟩
  obtain ⟨hOut, hIn⟩ := h δ hδ hδβ
  exact (dense_of_mem_residual ((hOut s trivial selOut hη).and (hIn s hs selIn hη'))).nonempty

/-- The member selections of a proved family window (`CylindricalFredholm.familySelection_of_window`), chosen
once for every parameter, before the parameter. -/
def windowSelections (a : Dart E → Vec3) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (s : Finset E) (F : ActualFamily W' edge hRef upper hUpper s a) {r η : ℝ}
    (hW : CylindricalFredholm.FamilyCountWindow G φ edge hRef upper hUpper hR W' a hprofile s F r η) :
    MemberSelections G φ edge hRef upper hUpper hR W a hprofile s F r η :=
  fun b ↦ (CylindricalFredholm.familySelection_of_window G φ edge hRef upper hUpper hR W' a hprofile s F
    (r := r) (η := η) hW b).some

/-- **Consumer fit: the selections of the proved Fredholm windows.** A family window of
`CylindricalFredholm` (node `cylindrical-test-curves--all-strip-fredholm`) containing `δ` yields, by
`familySelection_of_window`, a member selection fixed before the parameter; the action then gives
residually many parameters at which that selection makes every strip regular. -/
theorem residual_regular_of_windows (hAct : AllStripRegularity G φ edge hRef upper hUpper hR W)
    (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := nativeVertexModel V) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (P a i) G.vertexConstraint
        (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))))
    (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → ∀ (s : Finset E) {r η : ℝ},
      δ < η →
      ∀ hW : CylindricalFredholm.FamilyCountWindow G φ edge hRef upper hUpper hR W' a
          (contDiff_cylindricalTestProfile (W').H ((W').C + 1)) s (Fam s) r η,
        ∀ᶠ b in residual HilbertParameters,
          CrossBlock.AllStripsRegular RD
            (lowerEmbedding G φ edge (P a (∅,false))
              (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
            (upperEmbedding edge hR s)
            (lowerEmbedding_range G φ edge (P a (∅,false))
              (contDiff_cylindricalTestProfile (W').H ((W').C + 1)))
            (upperEmbedding_range edge hR s)
            (windowSelections G φ edge hRef upper hUpper hR W a _ s (Fam s) hW b) δ := by
  obtain ⟨β, hβ, h⟩ := hAct a hEnd hFinite Fam
  refine ⟨β, hβ, fun δ hδ hδβ s r η hη hW ↦ ?_⟩
  exact (h δ hδ hδβ).1 s trivial
    (windowSelections G φ edge hRef upper hUpper hR W a _ s (Fam s) hW) hη

/-! ## The packages from the sub-packages -/

/-- Realized-chart regularity of a class, with the bridge, gives the consumer regularity of that class. -/
theorem classRegularity_of_actual (cls : StripClass)
    (hA : ActualClassRegularity G φ edge hRef upper hUpper hR W cls)
    (hC : SelectionConjugacy G φ edge hRef upper hUpper hR W) :
    ClassRegularity G φ edge hRef upper hUpper hR W cls := by
  intro a hEnd hFinite Fam
  obtain ⟨β, hβ, h⟩ := hA a hEnd hFinite Fam
  refine ⟨β, hβ, fun δ hδ hδβ ↦ ⟨?_, ?_⟩⟩
  · intro s hs r η sel hδη
    filter_upwards [(h δ hδ hδβ).1 s hs] with b hb
    intro input output u hu
    exact hC a _ s (Fam s) sel δ hδ hδη b u (hb u hu)
  · intro s hs r η sel hδη
    filter_upwards [(h δ hδ hδβ).2 s hs] with b hb
    intro input output u hu
    exact hC a _ s (Fam s) sel δ hδ hδη b u (hb u hu)

/-- **Package X from X1–X5.** -/
theorem crossRegularity_of_actual
    (hA : CrossActualRegularity G φ edge hRef upper hUpper hR W)
    (hC : SelectionConjugacy G φ edge hRef upper hUpper hR W) :
    CrossRegularity G φ edge hRef upper hUpper hR W :=
  classRegularity_of_actual G φ edge hRef upper hUpper hR W .cross hA hC

/-- **Package S from S1 and X5.** -/
theorem stationaryRegularity_of_actual
    (hA : StationaryActualRegularity G φ edge hRef upper hUpper hR W)
    (hC : SelectionConjugacy G φ edge hRef upper hUpper hR W) :
    StationaryRegularity G φ edge hRef upper hUpper hR W :=
  classRegularity_of_actual G φ edge hRef upper hUpper hR W .stationary hA hC

/-- **Package D from D1, D2 and X5.** -/
theorem diagonalRegularity_of_endData
    (hE : EndDataRegularity G φ edge hRef upper hUpper hR)
    (hT : DiagonalTransfer G φ edge hRef upper hUpper hR W)
    (hC : SelectionConjugacy G φ edge hRef upper hUpper hR W) :
    DiagonalRegularity G φ edge hRef upper hUpper hR W := by
  apply classRegularity_of_actual G φ edge hRef upper hUpper hR W .diagonal _ hC
  intro a hEnd hFinite Fam
  obtain ⟨β₁, hβ₁, h₁⟩ := hE a hEnd hFinite
  obtain ⟨β₂, hβ₂, h₂⟩ := hT a hEnd hFinite Fam
  refine ⟨min β₁ β₂, lt_min hβ₁ hβ₂, fun δ hδ hδβ ↦ ?_⟩
  exact h₂ δ hδ (lt_of_lt_of_le hδβ (min_le_right _ _))
    (h₁ δ hδ (lt_of_lt_of_le hδβ (min_le_left _ _)))

/-- **Full checked assembly from the sub-packages.** -/
theorem allStripRegularity_of_subpackages
    (hX : CrossActualRegularity G φ edge hRef upper hUpper hR W)
    (hS : StationaryActualRegularity G φ edge hRef upper hUpper hR W)
    (hC : SelectionConjugacy G φ edge hRef upper hUpper hR W)
    (hE : EndDataRegularity G φ edge hRef upper hUpper hR)
    (hT : DiagonalTransfer G φ edge hRef upper hUpper hR W) :
    AllStripRegularity G φ edge hRef upper hUpper hR W :=
  allStripRegularity_of_packages G φ edge hRef upper hUpper hR W
    (crossRegularity_of_actual G φ edge hRef upper hUpper hR W hX hC)
    (stationaryRegularity_of_actual G φ edge hRef upper hUpper hR W hS hC)
    (diagonalRegularity_of_endData G φ edge hRef upper hUpper hR W hE hT hC)

end JainFirst.Unconditional.CylindricalRegularity

/-! ## Enforced axiom guards -/

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.allStripRegularity_of_subpackages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.allStripRegularity_of_subpackages

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.classRegularity_of_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.classRegularity_of_actual

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.allStripRegularity_of_packages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.allStripRegularity_of_packages

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.exists_regular_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.exists_regular_member

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.residual_regular_of_windows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.residual_regular_of_windows
