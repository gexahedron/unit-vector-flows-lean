module

public import JainFirst.Unconditional.CylindricalRegularity.Aligned.Stationary
public import JainFirst.Unconditional.CylindricalRegularity.Aligned.Cross
public import JainFirst.Unconditional.CylindricalRegularity.Assembly

/-!
# Closing module for stationary and cross regularity on the retained aligned families

Joins the two closed actions `cylindrical-test-curves--stationary-regularity`
(`retainedStationaryRegularity`) and `cylindrical-test-curves--cross-regularity`
(`retainedCrossRegularAt_of_jointWindows`, `retainedCrossRegularity`) on the literal
retained families `retainedFamily hQ W p s` and `retainedData hQ W p s b`, and records
their direct consumer assembly into `CrossBlock.AllStripsRegular` once diagonal
regularity is supplied for the selected end parameter `p*` at `δ` (the open consumer
`cylindrical-test-curves--all-strip-regularity`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Aligned

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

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

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance alignedMainChartedInst : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance alignedMainManifoldInst : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- One combined `(p, b)`-uniform cap `β > 0` preceding `δ`, `p*`, the selections, and `b`,
below which both `RetainedStationaryRegularAt` and `RetainedCrossRegularAt` hold simultaneously
for every end parameter `p` on the literal retained families `retainedFamily hQ W p s`. -/
theorem retained_stationary_and_cross_cap
    (hU : EndCollar G edge hRef upper hUpper hR a U) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
      RetainedStationaryRegularAt hQ W δ ∧
      ∀ p : HilbertParameters, RetainedCrossRegularAt hQ W δ p := by
  obtain ⟨βS, hβS, hS⟩ := retainedStationaryRegularity hQ W hU
  obtain ⟨βX, hβX, hX⟩ := retainedCrossRegularity hQ W hU
  exact ⟨min βS βX, lt_min hβS hβX, fun δ hδ hδβ ↦
    ⟨hS δ hδ (hδβ.trans_le (min_le_left _ _)),
     hX δ hδ (hδβ.trans_le (min_le_right _ _))⟩⟩

/-- Consumer-fit assembly for `cylindrical-test-curves--all-strip-regularity`:
at a fixed positive weight `δ` and end parameter `p`, combining `RetainedStationaryRegularAt`,
`RetainedCrossRegularAt`, and realized-chart diagonal regularity for `p` yields residually
many parameters `b` at which `retainedData hQ W p s b` satisfies `CrossBlock.AllStripsRegular`
for every member selection fixed before `b` in a window containing `δ`, for the outgoing profile
at every stage and the incoming profile at every proper stage (`edge ∉ s`). -/
theorem retained_allStripsRegular_of_diagonal {δ : ℝ} (hδ : 0 < δ) (p : HilbertParameters)
    (hStat : RetainedStationaryRegularAt hQ W δ)
    (hCross : RetainedCrossRegularAt hQ W δ p)
    (hDiagOut : ∀ (s : Finset E) (b : HilbertParameters)
      {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
      (u : Strip (retainedData hQ W p s b) input output),
      StripClass.diagonal.mem u →
      ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane
          (lowerEmbedding G φ edge (P (∅, false))
            (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u)
    (hDiagIn : ∀ (s : Finset E), edge ∉ s → ∀ (b : HilbertParameters)
      {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)}
      (u : Strip (retainedData hQ W p s b) input output),
      StripClass.diagonal.mem u →
      ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane
          (lowerEmbedding G φ edge (P (∅, false))
            (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u) :
    (∀ (s : Finset E) {r η : ℝ}
      (sel : RetainedMemberSelections hQ W
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s r η),
      δ < η →
      ∀ᶠ b in residual HilbertParameters,
        CrossBlock.AllStripsRegular RD
          (lowerEmbedding G φ edge (P (∅, false))
            (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
          (upperEmbedding edge hR s)
          (lowerEmbedding_range G φ edge (P (∅, false))
            (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
          (upperEmbedding_range edge hR s) (sel b) δ) ∧
    (∀ (s : Finset E), edge ∉ s → ∀ {r η : ℝ}
      (sel : RetainedMemberSelections hQ W
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s r η),
      δ < η →
      ∀ᶠ b in residual HilbertParameters,
        CrossBlock.AllStripsRegular RD
          (lowerEmbedding G φ edge (P (∅, false))
            (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
          (upperEmbedding edge hR s)
          (lowerEmbedding_range G φ edge (P (∅, false))
            (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
          (upperEmbedding_range edge hR s) (sel b) δ) := by
  refine ⟨?_, ?_⟩
  · intro s r η sel hδη
    filter_upwards [hCross.1 s sel hδη] with b hb
    refine ⟨hδ, hδη, fun {input output} u ↦ ?_⟩
    rcases StripClass.mem_partition u with h | h | h
    · exact hb u h
    · exact hStat.1 p s b (sel b) hδη u h
    · exact Conjugacy.levelRegular_of_actualStripStateRegular RD _ _ _ _ (sel b)
        (retainedData_hamiltonian_zero hQ W s p b) hδ hδη u (hDiagOut s b u h)
  · intro s he r η sel hδη
    filter_upwards [hCross.2 s he sel hδη] with b hb
    refine ⟨hδ, hδη, fun {input output} u ↦ ?_⟩
    rcases StripClass.mem_partition u with h | h | h
    · exact hb u h
    · exact hStat.2 p s he b (sel b) hδη u h
    · exact Conjugacy.levelRegular_of_actualStripStateRegular RD _ _ _ _ (sel b)
        (retainedData_hamiltonian_zero hQ W s p b) hδ hδη u (hDiagIn s he b u h)

/-- Single-parameter consumer fit at a proper stage `edge ∉ s`: intersecting the outgoing and
incoming residual sets yields one Hilbert parameter `b` making the single retained datum
`retainedData hQ W p s b` satisfy `CrossBlock.AllStripsRegular` for both profiles
simultaneously (a residual subset of the complete space `HilbertParameters` is dense, hence
nonempty). -/
theorem exists_retained_regular_member_of_diagonal {δ : ℝ} (hδ : 0 < δ) (p : HilbertParameters)
    (hStat : RetainedStationaryRegularAt hQ W δ)
    (hCross : RetainedCrossRegularAt hQ W δ p)
    (hDiagOut : ∀ (s : Finset E) (b : HilbertParameters)
      {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
      (u : Strip (retainedData hQ W p s b) input output),
      StripClass.diagonal.mem u →
      ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane
          (lowerEmbedding G φ edge (P (∅, false))
            (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u)
    (hDiagIn : ∀ (s : Finset E), edge ∉ s → ∀ (b : HilbertParameters)
      {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)}
      (u : Strip (retainedData hQ W p s b) input output),
      StripClass.diagonal.mem u →
      ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane
          (lowerEmbedding G φ edge (P (∅, false))
            (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u)
    (s : Finset E) (he : edge ∉ s) {r η r' η' : ℝ}
    (selOut : RetainedMemberSelections hQ W
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s r η)
    (selIn : RetainedMemberSelections hQ W
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s r' η')
    (hδη : δ < η) (hδη' : δ < η') :
    ∃ b : HilbertParameters,
      CrossBlock.AllStripsRegular RD
        (lowerEmbedding G φ edge (P (∅, false))
          (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge (P (∅, false))
          (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
        (upperEmbedding_range edge hR s) (selOut b) δ ∧
      CrossBlock.AllStripsRegular RD
        (lowerEmbedding G φ edge (P (∅, false))
          (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge (P (∅, false))
          (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
        (upperEmbedding_range edge hR s) (selIn b) δ := by
  obtain ⟨hOut, hIn⟩ :=
    retained_allStripsRegular_of_diagonal hQ W hδ p hStat hCross hDiagOut hDiagIn
  exact (dense_of_mem_residual ((hOut s selOut hδη).and (hIn s he selIn hδη'))).nonempty

end JainFirst.Unconditional.CylindricalRegularity.Aligned
