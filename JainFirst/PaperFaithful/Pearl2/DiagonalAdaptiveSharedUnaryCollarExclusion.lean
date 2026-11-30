module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryShearField
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryRoots
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumTopology
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase

/-! The common bounded shears cannot create a rigid adjacent incidence
near a collision of the actual normalized marks. -/

public noncomputable section

open Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "e" => trineShearCoordinates
local notation "H" => trineHomeomorphSO3
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p" k => trineShearMorsePoint k

private def lowerZeros (k : Fin 4) : Set ProjectiveTrine :=
  ⋂ j : {j : Fin 4 // j < k}, (affineOpen j.val)ᶜ

private def upperZeros (z : Fin 4) : Set ProjectiveTrine :=
  ⋂ j : {j : Fin 4 // z < j}, (affineOpen j.val)ᶜ

private theorem lowerZeros_closed (k : Fin 4) : IsClosed (lowerZeros k) :=
  isClosed_iInter fun _ ↦ (isOpen_affineOpen _).isClosed_compl

private theorem upperZeros_closed (z : Fin 4) : IsClosed (upperZeros z) :=
  isClosed_iInter fun _ ↦ (isOpen_affineOpen _).isClosed_compl

private theorem stable_mem_lowerZeros {k : Fin 4} {q : TrineLevel} (h : q ∈ (Φ).stableSet (p k)) :
    e q ∈ lowerZeros k := by
  rw [trineAdaptive_same_stable, FirstUnaryBreaks.stable_iff_projective, rp3SymmetricField_mem_stableSet_iff] at h
  exact mem_iInter.2 fun j ↦ h.2 j.val j.property

private theorem unstable_mem_upperZeros {z : Fin 4} {q : TrineLevel} (h : q ∈ (Φ).unstableSet (p z)) :
    e q ∈ upperZeros z := by
  rw [trineAdaptive_same_unstable, trine_unstable_iff, rp3SymmetricField_mem_unstableSet_iff] at h
  exact mem_iInter.2 fun j ↦ h.2 j.val j.property

private theorem closed_flags_disjoint (k z : Fin 4) (hk : z < k) (a : ℝ) (q : TrineLevel)
    (hL : e ((sharedBinaryMove a).symm q) ∈ lowerZeros k) (hU : e q ∈ upperZeros z) : False := by
  rw [sharedBinaryMove_inverse, move_projective] at hL
  generalize e q = Q at hL hU
  induction Q using Projectivization.ind with
  | h v hv =>
    rw [coe_mapDiffeomorph, map_mk] at hL
    have hz (j : Fin 4) (hj : z < j) : v j = 0 :=
      not_ne_iff.mp ((mk_mem_affineOpen_iff j v hv).not.1 (mem_iInter.1 hU ⟨j, hj⟩))
    have ht (j : Fin 4) (hj : k ≤ j) : sharedBinaryShearLinear (-a) v j = 0 := by
      have hAbove (l : Fin 4) (hl : j ≤ l) : v l = 0 := hz l (lt_of_lt_of_le hk (hj.trans hl))
      fin_cases j
      · simp [sharedBinaryShearLinear, sharedBinaryTranslateCoefficients, hAbove 0 (by decide),
          hAbove 1 (by decide), hAbove 2 (by decide), hAbove 3 (by decide)]
      · simp [sharedBinaryShearLinear, sharedBinaryTranslateCoefficients, hAbove 1 (by decide),
          hAbove 2 (by decide), hAbove 3 (by decide)]
      · simp [sharedBinaryShearLinear, sharedBinaryTranslateCoefficients, hAbove 2 (by decide), hAbove 3 (by decide)]
      · exact hAbove 3 le_rfl
    apply (map_ne_zero_iff (sharedBinaryShearLinear (-a)) (LinearEquiv.injective _)).2 hv
    funext j
    rcases lt_or_ge j k with hj | hj
    · exact not_ne_iff.mp ((mk_mem_affineOpen_iff j _ _).not.1 (mem_iInter.1 hL ⟨j, hj⟩))
    · exact ht j hj

private theorem basedBoundary_joint_continuous (i : Fin 3) :
    Continuous (fun s : TrineLevel × Circle ↦ basedBoundary i s.1 s.2) := by
  have h : Continuous (fun s : TrineLevel × Circle ↦ H s.1 * H (Incidence.axialBoundary i s.2)) :=
    ((H).continuous.comp continuous_fst).mul
      ((H).continuous.comp ((FirstUnaryMorseBoundary.continuous_axialBoundary i).comp continuous_snd))
  refine ((H).symm.continuous.comp h).congr fun s ↦ ?_
  change (H).symm (H s.1 * H (Incidence.axialBoundary i s.2)) = basedBoundary i s.1 s.2
  rw [← basedBoundary_frame, Homeomorph.symm_apply_apply]

private theorem compact_open_exclusion {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace B] [T2Space B] (K : Set A) (hK : IsCompact K) (X : Set (A × B)) (hX : IsClosed X)
    (b : B) (h : ∀ a ∈ K, (a, b) ∉ X) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∀ a ∈ K, ∀ w ∈ U, (a, w) ∉ X := by
  let D := (K ×ˢ (univ : Set B)) ∩ X
  have hD : IsCompact D := (hK.prod isCompact_univ).inter_right hX
  let bad : Set B := Prod.snd '' D
  have hBad : IsClosed bad := (hD.image continuous_snd).isClosed
  refine ⟨badᶜ, hBad.isOpen_compl, ?_, ?_⟩
  · rintro ⟨⟨a, w⟩, hw, rfl⟩
    exact h a hw.1.1 hw.2
  · intro a ha w hw hw'
    exact hw ⟨(a, w), ⟨⟨ha, mem_univ w⟩, hw'⟩, rfl⟩

private def unaryCollarRelation (i : Fin 3) (k z : Fin 4) : Set ((ℝ × TrineLevel) × Circle) :=
  {s | e ((sharedBinaryMove s.1.1).symm s.1.2) ∈ lowerZeros k ∧
    e (basedBoundary i s.1.2 s.2) ∈ upperZeros z}

private theorem unaryCollarRelation_closed (i : Fin 3) (k z : Fin 4) :
    IsClosed (unaryCollarRelation i k z) := by
  let S := (ℝ × TrineLevel) × Circle
  let low : Set (ℝ × TrineLevel) :=
    (fun s : ℝ × TrineLevel ↦ (sharedBinaryMove s.1).symm s.2) ⁻¹' ((e) ⁻¹' lowerZeros k)
  let high : Set (TrineLevel × Circle) :=
    (fun s : TrineLevel × Circle ↦ basedBoundary i s.1 s.2) ⁻¹' ((e) ⁻¹' upperZeros z)
  have hLow : IsClosed low :=
    ((lowerZeros_closed k).preimage (e).continuous).preimage sharedBinaryMove_inverse_smooth.continuous
  have hHigh : IsClosed high :=
    ((upperZeros_closed z).preimage (e).continuous).preimage (basedBoundary_joint_continuous i)
  have hFirst : Continuous (Prod.fst : S → ℝ × TrineLevel) := continuous_fst
  have hSecond : Continuous (Prod.snd : S → Circle) := continuous_snd
  have hNode : Continuous (fun s : S ↦ s.1.2) :=
    (continuous_snd : Continuous (Prod.snd : ℝ × TrineLevel → TrineLevel)).comp hFirst
  have hPair : Continuous (fun s : S ↦ (s.1.2, s.2)) := hNode.prodMk hSecond
  change IsClosed ((Prod.fst : S → ℝ × TrineLevel) ⁻¹' low ∩
    (fun s : S ↦ (s.1.2, s.2)) ⁻¹' high)
  exact (hLow.preimage hFirst).inter (hHigh.preimage hPair)

/-- The same open neighborhood works for every node and every bounded
coefficient of the chosen family. The flags in the proof are closed,
so this also excludes arbitrarily near rigid configurations. -/
theorem sharedUnaryCollar_exclusion (i : Fin 3) (k z : Fin 4) (hk : z < k) :
    ∃ U : Set Circle, IsOpen U ∧ (1 : Circle) ∈ U ∧
      ∀ (a : ℝ) (q : TrineLevel) (w : Circle),
        a ∈ Icc (-1 : ℝ) 1 → w ∈ U →
        (sharedBinaryMove a).symm q ∈ (Φ).stableSet (p k) →
        basedBoundary i q w ∈ (Φ).unstableSet (p z) → False := by
  let K : Set (ℝ × TrineLevel) := Icc (-1 : ℝ) 1 ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set TrineLevel))
  have hOne (r : ℝ × TrineLevel) (_ : r ∈ K) : (r, (1 : Circle)) ∉ unaryCollarRelation i k z := by
    intro h
    change e ((sharedBinaryMove r.1).symm r.2) ∈ lowerZeros k ∧
      e (basedBoundary i r.2 1) ∈ upperZeros z at h
    rw [basedBoundary_one] at h
    exact closed_flags_disjoint k z hk r.1 r.2 h.1 h.2
  obtain ⟨U, hU, hMem, hRest⟩ := compact_open_exclusion K hK _
    (unaryCollarRelation_closed i k z) (1 : Circle) hOne
  refine ⟨U, hU, hMem, ?_⟩
  intro a q w ha hw hL hG
  have hForbidden : ((a, q), w) ∈ unaryCollarRelation i k z :=
    ⟨stable_mem_lowerZeros hL, unstable_mem_upperZeros hG⟩
  exact hRest (a, q) ⟨ha, mem_univ q⟩ w hw hForbidden

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
