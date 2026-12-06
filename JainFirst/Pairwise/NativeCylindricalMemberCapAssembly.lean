module

public import JainFirst.Pairwise.NativeCylindricalJointCapAssembly
public import JainFirst.Pairwise.NativeCylindricalMemberRateTransport

/-!
# Finite-carrier bounds on the actual retained end members

The compact and buffered cylindrical seed continuation caps already range over
their whole finite carriers. Apply those caps first, then transport the witnesses
without lowering their rates or altering the retained weight. The compact member
Hamiltonian fixes the entire physical chord and the moved lower brane. The two
cylindrical parameters fix both branes, the zero Hamiltonian and a common open germ
at every chord of each required profile.

The result includes the cylindrical member endpoint spectra/rates, compact member
physical/final spectra at the same gap and final-frame rates, the joint member
Fredholm windows, both end-weight properties, the three planar inverse bounds,
and the existing seed continuation cap. It does not construct continuation
homotopies with selected-member endpoint values. Endpoint agreement and estimates
for such moving-boundary or homotopy equations require their own continuation
data; the ordinary member windows here are not windows for those equations.
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalMemberCapAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalJointCapAssembly
  JainFirst.Pairwise.NativeCylindricalMemberRateTransport
  JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData.Selection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (T : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P" => originalHeightData hRef Up hUp a
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "B₁" i:max =>
  nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i
local notation "CF" A:max => chordFinalLowerBrane A B₀
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow T
local notation "Seed" s:max => actualSharedData edge hRef Up hUp s a
  (R * horizontalTraceRotation.im)
local notation "L₀" hp:max => lowerBrane G φ edge (P (∅, false)) hp
local notation "L₁" s:max => upperBrane edge hR s

private instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

private instance : IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

/-- The entire moved lower compact brane is unchanged for the member,
not just its support or tangent plane at a single chord. -/
theorem compactFinalLower_eq_seed (Q : EndFamily hRef Up hUp a U)
    (b : HilbertParameters) (i : Finset E × Bool) :
    (CF (Q.data b i)) = (CF (P i)) := by
  unfold chordFinalLowerBrane
  rw [chordFlow_eq_of_hamiltonian (Q.sameHamiltonian b i)]

/-- Final-frame bounds for every actual member physical chord and
both end directions, in its actual moved-brane parametrization. -/
def CompactMemberRateWeight (Q : EndFamily hRef Up hUp a U) (δ : ℝ) : Prop :=
  ∀ (b : HilbertParameters) (i : Finset E × Bool)
    (g : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (Q.data b i) i)
    (out : Bool),
    ∃ (x : (CF (Q.data b i)).carrier) (y : (B₁ i).carrier)
      (_ : (CF (Q.data b i)).embedding x = g.val chordFinish)
      (_ : (B₁ i).embedding y = g.val chordFinish)
      (W : ZeroHEndRateWitness (finrank ℝ (CF (Q.data b i)).modelSpace)
        (supportFinalData Q b i) (CF (Q.data b i)).embedding (B₁ i).embedding out x y),
      δ < W.rate

/-- Finite-carrier compact continuation bounds transfer to the actual
member chords. Each witness is chosen on the identical seed chord before
its radius is restricted inside the common protected collar. -/
theorem compactMemberRateWeight_of_seed
    (Q : EndFamily hRef Up hUp a U)
    (hU : EndCollar G edge hRef Up hUp hR a U) {δ : ℝ}
    (hSeed : CylindricalCompactEndsAdmissible G φ edge hRef Up hUp hR a δ) :
    CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ := by
  intro b i g out
  let g₀ := chordOfHamiltonianEq (Q.sameHamiltonian b i) g
  obtain ⟨x, y, hx, hy, W, hW⟩ := (hSeed.2 i).2.2.2 g₀ out
  let g₁ : EndChord G edge hR (P i) i := g₀
  obtain ⟨W', hW'⟩ := exists_uniformRate_finalEndMembers Q hU i g₁ W hx b
  rw [compactFinalLower_eq_seed (G := G) (φ := φ) Q b i]
  exact ⟨x, y, hx, hy, W', hW'.symm ▸ hW⟩

/-- The physical-to-final-frame comparison is applied to the member
itself and retains its exact spectral gap. -/
theorem compactMember_finalSpectral
    (Q : EndFamily hRef Up hUp a U) (b : HilbertParameters) (i : Finset E × Bool)
    (g : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (Q.data b i) i)
    {gap : ℝ}
    (hGap : EndSpectralRealization (Q.data b i) B₀ (B₁ i)
      (chordFlow (Q.data b i) 0) g gap) :
    EndSpectralRealization (supportFinalData Q b i) (CF (Q.data b i)) (B₁ i)
      (fun _ x ↦ x) (chordFinalFrameChord (Q.data b i) hσ g) gap := by
  have hLow := graphLagrangianObligation G φ Floer.V2.Label.vertex
  exact endSpectralRealization_chordFinalFrame (Q.data b i) hσ B₀ (B₁ i)
    (graphBranes_support G φ Floer.V2.Label.vertex) rfl hLow.isEmbedding.injective
    (hLow.isImmersion.contMDiff.mdifferentiable (by simp)) g hGap

/-- The gap used in each actual compact physical end is also realized in
its literal final-time frame. -/
def CompactMemberSpectralWeight (Q : EndFamily hRef Up hUp a U) (δ : ℝ) : Prop :=
  ∀ b : HilbertParameters,
    ∃ gap : ∀ i : Finset E × Bool,
        nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (Q.data b i) i → ℝ,
      ∀ i g, JainFirst.NativeInterface.AdmissibleWeight δ (gap i g) ∧
        EndSpectralRealization (Q.data b i) B₀ (B₁ i) (chordFlow (Q.data b i) 0) g (gap i g) ∧
        EndSpectralRealization (supportFinalData Q b i) (CF (Q.data b i)) (B₁ i)
          (fun _ x ↦ x) (chordFinalFrameChord (Q.data b i) hσ g) (gap i g)

theorem compactMemberSpectralWeight_of_physical
    (Q : EndFamily hRef Up hUp a U) {δ : ℝ}
    (h : MemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) (Q := Q) δ) :
    CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ := by
  intro b
  obtain ⟨gap, hgap⟩ := h b
  exact ⟨gap, fun i g ↦ ⟨(hgap i g).1, (hgap i g).2,
    compactMember_finalSpectral Q b i g (hgap i g).2⟩⟩

/-- The actual noncompact member endpoint spectra and local end rates for
one of the two literal buffered profiles. No seed Fredholm window appears
in this statement: the higher assembly uses the joint member window. -/
def EdgeMemberSpectralRateWeight (s : Finset E) {profile : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ profile) (δ : ℝ) : Prop :=
  ∀ (bEnd bCyl : HilbertParameters)
    (g : HamiltonianChord (retainedData hQ T bEnd s bCyl)
      (L₀ hp).support (L₁ s).support),
    (∃ gap, JainFirst.NativeInterface.AdmissibleWeight δ gap ∧
      EndSpectralRealization (retainedData hQ T bEnd s bCyl) (L₀ hp) (L₁ s)
        (fun _ x ↦ x) g gap) ∧
    ∀ out : Bool, ∃ (x : (L₀ hp).carrier) (y : (L₁ s).carrier)
      (_ : (L₀ hp).embedding x = g.val chordStart)
      (_ : (L₁ s).embedding y = g.val chordStart)
      (W : ZeroHEndRateWitness (finrank ℝ (L₀ hp).modelSpace)
        (retainedData hQ T bEnd s bCyl) (L₀ hp).embedding (L₁ s).embedding out x y),
      δ < W.rate

/-- Both spectral realization and exact witness rate survive the genuine
two-parameter perturbation, by the common closed-set chord protection. -/
theorem edgeMemberSpectralRateWeight_of_seed
    (hU : EndCollar G edge hRef Up hUp hR a U)
    (s : Finset E) {profile : ℝ → ℝ} (hp : ContDiff ℝ ∞ profile)
    (hProfile : profile = (WB).outgoingProfile ∨
      (profile = (WB).incomingProfile ∧ edge ∉ s))
    {δ : ℝ} (hSeed : CylindricalEdgePairAdmissible G φ edge hRef Up hUp hR a hp s δ) :
    EdgeMemberSpectralRateWeight hQ T s hp δ := by
  intro bEnd bCyl g
  have hZero : ∀ t x, (Seed s).hamiltonian (t, x) = 0 := fun t x ↦
    actualSharedData_hamiltonian edge hRef Up hUp s a
      (R * horizontalTraceRotation.im) t x
  have hH : (retainedData hQ T bEnd s bCyl).hamiltonian = (Seed s).hamiltonian := by
    apply DFunLike.ext
    intro z
    exact (retainedData_hamiltonian_zero hQ T s bEnd bCyl z.1 z.2).trans
      (hZero z.1 z.2).symm
  let g₀ := chordOfHamiltonianEq hH g
  let g₁ : HamiltonianChord (Seed s)
      (cobordismFixedBoundaryLower profile (compactSupport edge (originalMovedLower G hRef Up hUp a)))
      (cobordismFixedBoundaryUpper hR (remainingStage edge s)) :=
    ⟨g₀.val, by
      refine ⟨?_, ?_, g₀.property.2.2.1, g₀.property.2.2.2⟩
      · exact Eq.mp (congrArg (fun L : Set _ ↦ g₀.val chordStart ∈ L)
          (lowerBrane_support G φ edge (P (∅, false)) hp)) g₀.property.1
      · exact Eq.mp (congrArg (fun L : Set _ ↦ g₀.val chordFinish ∈ L)
          (upperBrane_support edge hR s)) g₀.property.2.1⟩
  have hAvoid (t : ℝ) (τ : ChordInterval) : (t, g₁.val τ) ∉ frozenSet hQ T s := by
    rcases hProfile with heq | ⟨heq, he⟩
    · subst profile
      exact outgoingChord_not_mem_frozenSet hQ T s hU (Seed s) hZero g₁ t τ
    · subst profile
      exact incomingChord_not_mem_frozenSet hQ T s hU (Seed s) hZero he g₁ t τ
  constructor
  · obtain ⟨gap, hWeight, hSpec⟩ := hSeed.2.1 g₀
    exact ⟨gap, hWeight,
      spectralRealization_of_sameHamiltonian_chordGerm hH (L₀ hp) (L₁ s) g gap
        (fun t _ht ↦ retainedData_frozen_seed hQ T s bEnd bCyl _ (hAvoid t (chordParameter t)))
        hSpec⟩
  · intro out
    obtain ⟨x, y, hx, hy, W, hW⟩ := hSeed.2.2.2 g₀ out
    have hx' : (L₀ hp).embedding x = g₁.val chordStart := hx
    obtain ⟨W', hW'⟩ := exists_uniformRate_cylindricalMembers hQ T hU s profile
      hProfile g₁ W hx' bEnd bCyl
    exact ⟨x, y, hx, hy, W', hW'.symm ▸ hW⟩

/-- A single cap after fixing the height, collar and whole families,
before the weight or any end/cylindrical parameter is chosen. The old
continuation result supplies the retained seed data only; the two additional
finite-carrier caps supply the actual member endpoint transports above. -/
theorem exists_jointRetainedCap_with_memberSpectralRates
    (hU : EndCollar G edge hRef Up hUp hR a U)
    (ordinaryAxes : Dart E → Vec3) (hAxes : GenericHeightAxes G φ ordinaryAxes)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
      EndTupleWeight G φ edge hR a U Q δ ∧
      JointWindowWeight hQ T δ ∧ BufferedPlanarWeight T δ ∧
      CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ ∧
      CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ ∧
      (∀ s : Finset E, EdgeMemberSpectralRateWeight hQ T s
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ) ∧
      (∀ s : Finset E, edge ∉ s → EdgeMemberSpectralRateWeight hQ T s
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) ∧
      ∀ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        ContinuationFamilyEndpointsFixed G φ (a := ordinaryAxes) (F := F)
          (aL := aL) edge hRef Up hUp hR T a δ := by
  obtain ⟨βA, hβA, hAssembly⟩ :=
    exists_jointRetainedCap_with_memberSpectral_seedContinuation hQ T hU
      ordinaryAxes hAxes hε hπ
  obtain ⟨βC, hβC, hCompact⟩ := exists_cylindricalCompactEnds_cap G φ edge hRef Up hUp hR a
    (retained_seed_endpoints hQ) (retained_seed_chords_finite hQ)
  obtain ⟨βE, hβE, hEdge⟩ := exists_cylindricalEdgeEnds_cap G φ edge hRef Up hUp hR WB a
    (retained_seed_endpoints hQ) (retained_seed_chords_finite hQ)
  refine ⟨min βA (min βC βE), lt_min hβA (lt_min hβC hβE), fun δ hδ hδβ ↦ ?_⟩
  obtain ⟨hEnd, hWin, hPlanar, hSpectral, hContinuation⟩ :=
    hAssembly δ hδ (hδβ.trans_le (min_le_left _ _))
  have hδC : δ < βC := hδβ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδE : δ < βE := hδβ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hEdgeδ := hEdge δ hδ hδE
  exact ⟨hEnd, hWin, hPlanar, compactMemberSpectralWeight_of_physical Q hSpectral,
    compactMemberRateWeight_of_seed Q hU (hCompact δ hδ hδC),
    fun s ↦ edgeMemberSpectralRateWeight_of_seed hQ T hU s _ (Or.inl rfl) (hEdgeδ.2.1 s),
    fun s hs ↦ edgeMemberSpectralRateWeight_of_seed hQ T hU s _ (Or.inr ⟨rfl, hs⟩)
      (hEdgeδ.2.2 s hs),
    hContinuation⟩

end JainFirst.Pairwise.NativeCylindricalMemberCapAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalMemberCapAssembly.exists_jointRetainedCap_with_memberSpectralRates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalMemberCapAssembly.exists_jointRetainedCap_with_memberSpectralRates
