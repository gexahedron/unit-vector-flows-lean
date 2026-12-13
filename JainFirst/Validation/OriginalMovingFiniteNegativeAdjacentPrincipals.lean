module

public import JainFirst.Validation.OriginalMovingFiniteLeftNearChords
public import JainFirst.Validation.OriginalMovingOwnProfileTailAnchor
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailRealization
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# Exact negative-side adjacent principal full-path matching consumer

PRIVATE SOURCE ONLY. Compiler and the literal standard-three axiom guard are UNRUN.
Public source pin: 6f647a75.

This is the negative specialization of the first matching head in
OriginalMovingFiniteOneSideAdjacentAuxiliaries, source SHA256
428c1523b470b22edd5a602ec66c566aef8cb82e9c765783d6e60a0ea9395af6.
Only the side Bool is fixed to false. The original negative hSide proof
is retained; the genuine negative-only near-set supplier is invoked
directly instead of accepting nearness as an additional premise.
The independent own-profile tail-anchor source supplies both anchors.

The original actual hQ, W, pair, full translated Hamiltonian, c, T, u,
F, F.seq, ordering and all-centres exhaustion stay held. Both given
principal maps retain their independent DL, DR, lowerL, lowerR,
punctures and off-puncture closed-strip readers. Their actual complete
endpoint paths are not replaced by points or by new selected chords.

The conclusion is only inL=outR as equality of whole paths. There is no
common lower-set equality, profile completion, chain, no-loss, index,
inverse, or original rank-zero-to-one wrapper change.
-/

@[expose] public noncomputable section

namespace JainFirst.Private.OriginalMovingFiniteNegativeAdjacentPrincipals

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology


open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCentralSmallEnergy
  JainFirst.Unconditional.ContinuationHomotopySmallEnergy
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper axes Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR axes Uref Q)
  (W : NativeCylindricalTestWindow hR) (stage : Finset E) (p b : HilbertParameters)
  {direction : Bool}

local notation "R2" => ℝ × ℝ
local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "form" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p stage b
local notation "Lret" => movingLowerTrack G edge hRef upper hUpper WB axes direction
local notation "Uret" => (upperBrane edge hR stage).support
local notation "Bret" => cylindricalCompactPerturbationRegion edge WB
local notation "Lfix" => cobordismFixedBoundaryLower (WB).outgoingProfile
  (compactSupport edge (originalMovedLower G hRef upper hUpper axes))


local notation "Lend" => (fun b' : Bool ↦ Lret (if b' then chordFinish else chordStart))

variable
  (Kfirst : Family G φ edge hRef upper hUpper hR WB stage axes Aret direction)
  (Ksecond : Family G φ edge hRef upper hUpper hR WB stage axes Aret (!direction))
  (bfirst bsecond : HilbertParameters) (c : HilbertParameters × HilbertParameters)

local notation "datum" => (fun t ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond t c)
local notation "track" => lowerTrack G edge hRef upper hUpper WB axes direction

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold 𝓘(ℝ,(ℝ × ℝ) × ℝ) ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))






open JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Private.OriginalMovingFiniteLeftNearChords
  JainFirst.Private.OriginalMovingOwnProfileTailAnchor

/-- Two GIVEN adjacent original principal rows on the negative side of
the prescribed zero have equal own connecting complete paths. Their two
actual lower tracks and both same-profile native readers are independent.
The genuine same-F negative supplier pays the uniform near-set step. -/
theorem actual_finite_given_negative_adjacent_principal_full_paths_match
    (he : edge ∉ stage)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    {t : ℝ} (hTLimit : Tendsto T atTop (𝓝 t))
    {input output : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ∀ n, ContinuationStrip (datum (T n)) (track (T n)) (fun _ ↦ Uret)
      input.val output.val)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ}
    (F : Extra (fun (_ : Unit) (_ : ℕ) ↦ (0 : ℝ)) Pred N)
    (hEx : Exhausts (mass u) F)
    (e : Fin (N+1) ≃ (Unit ⊕ Fin N))
    (hOrder : ∀ n, StrictMono (fun r ↦ F.all (e r) n))
    (i j : Fin (N+1))
    (hAdjacent : j.val = i.val+1)
    (hGap : Tendsto (fun n ↦ F.all (e j) n-F.all (e i) n) atTop atTop)
    (hOneSide : j ≤ e.symm (Sum.inl ()))
    {delta B : ℝ}
    {DL DR : ContinuationData form}
    {lowerL lowerR : ChordInterval → Set M}
    {ZL ZR : Finset R2} {vL vR : R2 → M}
    (hProfileL : Profile u Bret delta B F.seq (F.all (e i))
      DL (lowerL ∘ stripParameter) ZL vL)
    (hProfileR : Profile u Bret delta B F.seq (F.all (e j))
      DR (lowerR ∘ stripParameter) ZR vR)
    {inL outL inR outR : C(ChordInterval,M)}
    (VL : ContinuationStrip DL lowerL (fun _ ↦ Uret) inL outL)
    (VR : ContinuationStrip DR lowerR (fun _ ↦ Uret) inR outR)
    (hReadL : ∀ q ∈ closedStrip \ (ZL : Set R2), stripMap VL.map q = vL q)
    (hReadR : ∀ q ∈ closedStrip \ (ZR : Set R2), stripMap VR.map q = vR q) :
    inL = outR := by
  let ChordSet : Set C(ChordInterval,M) :=
    range (fun x : HamiltonianChord Aret (Lret chordStart) Uret ↦ x.val)
  let _ : Finite (HamiltonianChord Aret (Lret chordStart) Uret) :=
    retained_cylindrical_tail_finite_chords hQ W stage p b Kfirst he false
  have hFinite : ChordSet.Finite := Set.finite_range _
  obtain ⟨rho,hRho,hSep⟩ := exists_pos_separation_of_finite hFinite
  by_contra hDifferent
  have hDistance : 0 < dist inL outR := dist_pos.mpr hDifferent
  let epsilon : ℝ := min (rho/4) (dist inL outR/8)
  have hEpsilon : 0 < epsilon := by
    dsimp [epsilon]
    exact lt_min (by positivity) (by positivity)
  have hRhoBound : epsilon ≤ rho/4 := min_le_left _ _
  have hDistanceBound : epsilon ≤ dist inL outR/8 := min_le_right _ _
  have hSeparation : ∀ x ∈ ChordSet, ∀ y ∈ ChordSet, x ≠ y → 2*epsilon ≤ dist x y := by
    intro x hx y hy hxy
    have h := hSep x hx y hy hxy
    linarith
  obtain ⟨R,hR,hNear⟩ :=
    actual_finite_left_eventually_uniform_near_complete_outer_chord_set
      hQ W stage p b Kfirst Ksecond bfirst bsecond c he T hT hTLimit u F hEx
      epsilon hEpsilon
  obtain ⟨a,ha,hAnchorL⟩ := same_dependent_profile_has_own_full_path_tail_anchor
    u hProfileL VL hReadL true hR hEpsilon
  obtain ⟨b₀,hb,hAnchorR⟩ := same_dependent_profile_has_own_full_path_tail_anchor
    u hProfileR VR hReadR false hR hEpsilon
  have hgap := hGap.eventually (eventually_ge_atTop (a+b₀))
  obtain ⟨n,hnNear,hnL,hnR,hnGap⟩ :=
    (hNear.and (hAnchorL.and (hAnchorR.and hgap))).exists
  let left := F.all (e i) n+a
  let right := F.all (e j) n-b₀
  have hab : left ≤ right := by dsimp [left,right]; linarith
  have hFar (s : ℝ) (hs : s ∈ Icc left right) :
      ∀ label, R ≤ |s-F.all label n| := by
    intro label
    have hRank : e.symm label ≤ i ∨ j ≤ e.symm label := by omega
    rcases hRank with hRank | hRank
    · have hc : F.all label n ≤ F.all (e i) n := by
        simpa only [Equiv.apply_symm_apply] using (hOrder n).monotone hRank
      have hh : F.all (e i) n+a ≤ s := hs.1
      have hd : R ≤ s-F.all label n := by linarith
      exact hd.trans (le_abs_self _)
    · have hc : F.all (e j) n ≤ F.all label n := by
        simpa only [Equiv.apply_symm_apply] using (hOrder n).monotone hRank
      have hh : s ≤ F.all (e j) n-b₀ := hs.2
      have hd : R ≤ F.all label n-s := by linarith
      rw [abs_sub_comm]
      exact hd.trans (le_abs_self _)
  have hSide (s : ℝ) (hs : s ∈ Icc left right) : s ≤ 0 := by
    have hc : F.all (e j) n ≤ F.all (Sum.inl ()) n := by
      simpa only [Equiv.apply_symm_apply] using (hOrder n).monotone hOneSide
    change F.all (e j) n ≤ 0 at hc
    have hh : s ≤ F.all (e j) n-b₀ := hs.2
    change s ≤ 0
    linarith
  obtain ⟨x,hx⟩ := hnNear left
    (hSide left (left_mem_Icc.mpr hab)) (hFar left (left_mem_Icc.mpr hab))
  obtain ⟨y,hy⟩ := hnNear right
    (hSide right (right_mem_Icc.mpr hab)) (hFar right (right_mem_Icc.mpr hab))
  have hxy : x.val = y.val := by
    apply eq_of_continuous_path_near (continuous_slice (u (F.seq n))) hab
      (F := ChordSet) (ε := epsilon)
    · exact hSeparation
    · intro s hs
      obtain ⟨z,hz⟩ := hnNear s (hSide s hs) (hFar s hs)
      exact ⟨z.val,⟨z,rfl⟩,hz⟩
    · exact ⟨x,rfl⟩
    · exact ⟨y,rfl⟩
    · exact hx
    · exact hy
  have hStart : dist (slice (u (F.seq n)) left) inL < epsilon := by
    simpa only [left,ite_true] using hnL
  have hFinish : dist (slice (u (F.seq n)) right) outR < epsilon := by
    simpa only [right,Bool.false_eq_true,ite_false,sub_eq_add_neg] using hnR
  have hLx : dist inL x.val < 2*epsilon := by
    calc
      _ ≤ dist inL (slice (u (F.seq n)) left) +
          dist (slice (u (F.seq n)) left) x.val := dist_triangle _ _ _
      _ < epsilon+epsilon := add_lt_add (by simpa only [dist_comm] using hStart) hx
      _ = 2*epsilon := by ring
  have hyR : dist y.val outR < 2*epsilon := by
    calc
      _ ≤ dist y.val (slice (u (F.seq n)) right) +
          dist (slice (u (F.seq n)) right) outR := dist_triangle _ _ _
      _ < epsilon+epsilon := add_lt_add (by simpa only [dist_comm] using hy) hFinish
      _ = 2*epsilon := by ring
  have hContradiction : dist inL outR < 4*epsilon := by
    calc
      _ ≤ dist inL x.val + dist x.val outR := dist_triangle _ _ _
      _ = dist inL x.val + dist y.val outR := by rw [hxy]
      _ < 2*epsilon+2*epsilon := add_lt_add hLx hyR
      _ = 4*epsilon := by ring
  linarith

end JainFirst.Private.OriginalMovingFiniteNegativeAdjacentPrincipals

/-- info: 'JainFirst.Private.OriginalMovingFiniteNegativeAdjacentPrincipals.actual_finite_given_negative_adjacent_principal_full_paths_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingFiniteNegativeAdjacentPrincipals.actual_finite_given_negative_adjacent_principal_full_paths_match
