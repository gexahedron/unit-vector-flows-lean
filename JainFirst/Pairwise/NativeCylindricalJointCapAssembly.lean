module

public import JainFirst.Unconditional.CylindricalAlignedMembers.Fredholm
public import JainFirst.Unconditional.CylindricalEndData.Selection.Main
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Packages
public import JainFirst.Unconditional.ContinuationWeight.Main
public import JainFirst.Unconditional.CylindricalEndData.Gaps.Main

/-!
# One original weight for the retained cylindrical end family

This attaches three existing cap producers to the very same retained height,
collar, end family and cylindrical families: the two-parameter ordinary
Fredholm windows, both compact end-weight properties, and the three literal
buffered planar slope inverses. The external continuation cap is an input:
this module also retains the physical-end spectral realizations of all end-family
members. It does not claim that a continuation theorem for a seed has already
been transported to every member of the retained end family.

Every cap is chosen before the weight, the end parameter, and the cylindrical
parameter. No selected weight is shrunk afterwards.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalJointCapAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance jointCapExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]


variable {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)


/-- The actual two-parameter native Fredholm windows, uniform over the
complete outgoing carriers and all required incoming carriers. -/
def JointWindowWeight (δ : ℝ) : Prop :=
  (∀ s : Finset E, ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
    JointCountWindow hQ W
      (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) s r η) ∧
  (∀ s : Finset E, edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
    JointCountWindow hQ W
      (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) s r η)

/-- The three original crossing gaps and their actual weighted scalar
principal inverses at one supplied weight. -/
def BufferedPlanarWeight (δ : ℝ) : Prop :=
  δ < -Real.arctan (deriv (NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile (NativeCylindricalAdmissible.bufferedWindow W).outgoingCrossing) ∧
  δ < -Real.arctan (deriv (NativeCylindricalAdmissible.bufferedWindow W).incomingProfile (NativeCylindricalAdmissible.bufferedWindow W).torusCrossing) ∧
  δ < -Real.arctan (deriv (NativeCylindricalAdmissible.bufferedWindow W).incomingProfile (NativeCylindricalAdmissible.bufferedWindow W).antidiagonalCrossing) ∧
  (stripConstantPrincipal scalarStripComplexStructure δ
    (incomingPlanarSlopePlanes (deriv (NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile (NativeCylindricalAdmissible.bufferedWindow W).outgoingCrossing)) 4).IsInvertible ∧
  (stripConstantPrincipal scalarStripComplexStructure δ
    (incomingPlanarSlopePlanes (deriv (NativeCylindricalAdmissible.bufferedWindow W).incomingProfile (NativeCylindricalAdmissible.bufferedWindow W).torusCrossing)) 4).IsInvertible ∧
  (stripConstantPrincipal scalarStripComplexStructure δ
    (incomingPlanarSlopePlanes (deriv (NativeCylindricalAdmissible.bufferedWindow W).incomingProfile (NativeCylindricalAdmissible.bufferedWindow W).antidiagonalCrossing)) 4).IsInvertible

/-- Physical end-spectral realizations of the literal compact end members,
uniform over `p` and the whole chord carrier. -/
def MemberSpectralWeight (δ : ℝ) : Prop :=
  ∀ p : HilbertParameters, ∃ gap : ∀ i : Finset E × Bool,
      nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (Q.data p i) i → ℝ,
    ∀ i g, JainFirst.NativeInterface.AdmissibleWeight δ (gap i g) ∧
      EndSpectralRealization (Q.data p i) (graphBranes G φ Floer.V2.Label.vertex)
        (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
        (chordFlow (Q.data p i) 0) g (gap i g)

/-- Combine the actual retained-family Fredholm cap, the false/image end
caps at the same collar, and the three buffered planar gap caps, below a
supplied continuation cap. The conclusion works for every positive weight
below it, and all caps precede both perturbation parameters. -/
theorem exists_jointRetainedCap
    (hU : EndCollar G edge (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U)
    (continuationCap : ℝ) (hContinuationCap : 0 < continuationCap) :
    ∃ β > (0 : ℝ), β ≤ continuationCap ∧
      ∀ δ : ℝ, 0 < δ → δ < β →
        EndTupleWeight G φ edge hR a U Q δ ∧
        JointWindowWeight hQ W δ ∧ BufferedPlanarWeight W δ ∧ δ < continuationCap := by
  obtain ⟨βJ, hβJ, hJoint⟩ := joint_count_cap hQ W hU
  obtain ⟨βE, hβE, hEnd⟩ := endTupleWeightCap G φ edge hR a
    (retained_seed_endpoints hQ) (retained_seed_chords_finite hQ) U hU
  obtain ⟨βP, hβP, hGapO, hGapT, hGapA, hPlanar⟩ :=
    Unconditional.CylindricalRegularity.Diagonal.exists_crossing_planarCap (NativeCylindricalAdmissible.bufferedWindow W)
  let β := min (min βJ βE) (min βP continuationCap)
  have hβ : 0 < β := lt_min (lt_min hβJ hβE) (lt_min hβP hContinuationCap)
  have hβJ' : β ≤ βJ := (min_le_left _ _).trans (min_le_left _ _)
  have hβE' : β ≤ βE := (min_le_left _ _).trans (min_le_right _ _)
  have hβP' : β ≤ βP := (min_le_right _ _).trans (min_le_left _ _)
  have hβC' : β ≤ continuationCap := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β, hβ, hβC', fun δ hδ hδβ ↦ ?_⟩
  have hδP : δ < βP := hδβ.trans_le hβP'
  obtain ⟨hInvO, hInvT, hInvA⟩ := hPlanar δ hδ.le hδP
  exact ⟨hEnd Q δ hδ (hδβ.trans_le hβE'),
    hJoint δ hδ (hδβ.trans_le hβJ'),
    ⟨hδP.trans_le hGapO, hδP.trans_le hGapT, hδP.trans_le hGapA,
      hInvO, hInvT, hInvA⟩, hδβ.trans_le hβC'⟩

/-- Any local selector may retain its complete acceptance predicate while
choosing the one cylindrical weight below the assembled cap. The weight is
not changed after the selector returns. -/
theorem exists_jointRetainedWeight
    (hU : EndCollar G edge (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U)
    (continuationCap : ℝ) (hContinuationCap : 0 < continuationCap)
    (Acceptance : ℝ → Prop)
    (hSelect : ∀ β : ℝ, 0 < β → ∃ δ > (0 : ℝ), δ < β ∧ Acceptance δ) :
    ∃ δ > (0 : ℝ), Acceptance δ ∧
      EndTupleWeight G φ edge hR a U Q δ ∧
      JointWindowWeight hQ W δ ∧ BufferedPlanarWeight W δ ∧ δ < continuationCap := by
  obtain ⟨β, hβ, _, hCap⟩ := exists_jointRetainedCap hQ W hU continuationCap hContinuationCap
  obtain ⟨δ, hδ, hδβ, hAccept⟩ := hSelect β hβ
  exact ⟨δ, hδ, hAccept, hCap δ hδ hδβ⟩

/-- Specialize the external cap to the proved continuation cap of the same
retained seed references. This keeps all endpoint/final-frame spectral and
exact-collar conclusions of that producer. It does not assert an unproved
transport of those continuation endpoints to `Q.data p` for arbitrary `p`. -/
theorem exists_jointRetainedCap_with_seedContinuation
    (hU : EndCollar G edge (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U)
    (ordinaryAxes : Dart E → Vec3) (hAxes : GenericHeightAxes G φ ordinaryAxes)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
      EndTupleWeight G φ edge hR a U Q δ ∧
      JointWindowWeight hQ W δ ∧ BufferedPlanarWeight W δ ∧
      ∀ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        Unconditional.ContinuationWeight.ContinuationFamilyEndpointsFixed G φ
          (a := ordinaryAxes) (F := F) (aL := aL) edge (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR W a δ := by
  obtain ⟨βC, hβC, hCont⟩ :=
    Unconditional.ContinuationWeight.continuationCommonWeightCap G φ
      ordinaryAxes hAxes hε hπ edge (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR W a
      (retained_seed_endpoints hQ) (retained_seed_chords_finite hQ)
  obtain ⟨β, hβ, _, hCap⟩ := exists_jointRetainedCap hQ W hU βC hβC
  refine ⟨β, hβ, fun δ hδ hδβ ↦ ?_⟩
  obtain ⟨hEnd, hWindow, hPlanar, hδC⟩ := hCap δ hδ hδβ
  exact ⟨hEnd, hWindow, hPlanar, hCont δ hδ hδC⟩

/-- Attach the proved physical member-gap producer to the same cap without
changing the end family or the height. Gaps are assigned to the full member
chords; only the weight is initially chosen below their common positive cap. -/
theorem exists_jointRetainedCap_with_memberSpectral
    (hU : EndCollar G edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U)
    (continuationCap : ℝ) (hContinuationCap : 0 < continuationCap) :
    ∃ β > (0 : ℝ), β ≤ continuationCap ∧
      ∀ δ : ℝ, 0 < δ → δ < β →
        EndTupleWeight G φ edge hR a U Q δ ∧
        JointWindowWeight hQ W δ ∧ BufferedPlanarWeight W δ ∧
        MemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) (Q := Q) δ ∧
        δ < continuationCap := by
  obtain ⟨βA, hβA, hβAC, hAssembly⟩ :=
    exists_jointRetainedCap hQ W hU continuationCap hContinuationCap
  obtain ⟨βS, hβS, hSpectral⟩ :=
    Unconditional.CylindricalEndData.Gaps.memberEndGaps_uniform G φ edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a
      (retained_seed_endpoints hQ) (retained_seed_chords_finite hQ) U hU Q hQ
  refine ⟨min βA βS, lt_min hβA hβS, (min_le_left _ _).trans hβAC,
    fun δ hδ hδβ ↦ ?_⟩
  have hδA : δ < βA := hδβ.trans_le (min_le_left _ _)
  have hδS : δ < βS := hδβ.trans_le (min_le_right _ _)
  obtain ⟨hEnd, hWindow, hPlanar, hδC⟩ := hAssembly δ hδ hδA
  refine ⟨hEnd, hWindow, hPlanar, ?_, hδC⟩
  intro p
  obtain ⟨gap, hgap⟩ := hSpectral p
  exact ⟨gap, fun i g ↦ ⟨Unconditional.ContinuationWeight.admissibleWeight_mono
    hδ hδS.le (hgap i g).1, (hgap i g).2⟩⟩

/-- One cap simultaneously retains the actual member physical-end spectra,
the joint ordinary windows, both end-weight properties, the three planar
inverse bounds, and the proved seed-reference continuation package. -/
theorem exists_jointRetainedCap_with_memberSpectral_seedContinuation
    (hU : EndCollar G edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U)
    (ordinaryAxes : Dart E → Vec3) (hAxes : GenericHeightAxes G φ ordinaryAxes)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
      EndTupleWeight G φ edge hR a U Q δ ∧
      JointWindowWeight hQ W δ ∧ BufferedPlanarWeight W δ ∧
      MemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) (Q := Q) δ ∧
      ∀ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        Unconditional.ContinuationWeight.ContinuationFamilyEndpointsFixed G φ
          (a := ordinaryAxes) (F := F) (aL := aL) edge
          (Native.Slice.Block.productStructure_compatible (Dart E))
          (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR W a δ := by
  obtain ⟨βC, hβC, hCont⟩ :=
    exists_jointRetainedCap_with_seedContinuation hQ W hU ordinaryAxes hAxes hε hπ
  obtain ⟨β, hβ, _, hCap⟩ :=
    exists_jointRetainedCap_with_memberSpectral hQ W hU βC hβC
  refine ⟨β, hβ, fun δ hδ hδβ ↦ ?_⟩
  obtain ⟨hEnd, hWindow, hPlanar, hSpectral, hδC⟩ := hCap δ hδ hδβ
  exact ⟨hEnd, hWindow, hPlanar, hSpectral, (hCont δ hδ hδC).2.2.2⟩

end JainFirst.Pairwise.NativeCylindricalJointCapAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalJointCapAssembly.exists_jointRetainedCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalJointCapAssembly.exists_jointRetainedCap

/-- info: 'JainFirst.Pairwise.NativeCylindricalJointCapAssembly.exists_jointRetainedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalJointCapAssembly.exists_jointRetainedWeight

/-- info: 'JainFirst.Pairwise.NativeCylindricalJointCapAssembly.exists_jointRetainedCap_with_seedContinuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalJointCapAssembly.exists_jointRetainedCap_with_seedContinuation

/-- info: 'JainFirst.Pairwise.NativeCylindricalJointCapAssembly.exists_jointRetainedCap_with_memberSpectral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalJointCapAssembly.exists_jointRetainedCap_with_memberSpectral

/-- info: 'JainFirst.Pairwise.NativeCylindricalJointCapAssembly.exists_jointRetainedCap_with_memberSpectral_seedContinuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalJointCapAssembly.exists_jointRetainedCap_with_memberSpectral_seedContinuation
