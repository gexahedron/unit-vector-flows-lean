module

public import JainFirst.Unconditional.CylindricalAlignedMembers.Fredholm
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Main

/-!
# Diagonal regularity on the literal retained two-parameter families

The joint uniform engine is retained in its every-certified-frame form,
not projected from a single chosen native frame. One cap precedes both
parameters and every strip. Literal baseline equality re-types the SAME
retained family, copying all data fields verbatim. The proved correspondence,
actual same-fibre split and end-frame transport then supply diagonal regularity.
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalRetainedDiagonal

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAlignedChords
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalFredholm
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity.Diagonal
  JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence

open JainFirst.Unconditional

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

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
local notation "A₀" s:max => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))


variable (hU : EndCollar G edge hRef upper hUpper hR a U)

private def ProductFrameWindow {profile : ℝ → ℝ}
    (hprofile : ContDiff ℝ ∞ profile) (s : Finset E) (η : ℝ) : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < η → ∀ (p b : HilbertParameters)
    {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ profile) (L₁ s)}
    (u : Strip (retainedData hQ W p s b) input output),
    ProductFrameFredholmAt RD (retainedData hQ W p s b)
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) u δ

include hU in
private theorem outgoing_productFrame_window (s : Finset E) :
    ∃ η > (0 : ℝ), ProductFrameWindow hQ W
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) s η := by
  classical
  have hProtected (g : HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s))
      (t : ℝ) : (t, g.val chordStart) ∉ frozenSet hQ W s :=
    outgoingChord_not_mem_frozenSet hQ W s hU (A₀ s)
      (fun r x ↦ actualSharedData_hamiltonian edge hRef upper hUpper s a
        (R * horizontalTraceRotation.im) r x) g t chordStart
  let hprofile : ContDiff ℝ ∞ (WB).outgoingProfile :=
    contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
  let j₀ := lowerEmbedding G φ edge (P (∅, false)) hprofile
  let j₁ := upperEmbedding edge hR s
  have hRange₀ : range j₀ = L₀ (WB).outgoingProfile :=
    lowerEmbedding_range G φ edge (P (∅, false)) hprofile
  have hRange₁ : range j₁ = L₁ s := upperEmbedding_range edge hR s
  have hZeroA : ∀ t x, (A₀ s).hamiltonian (t, x) = 0 := fun t x ↦
    actualSharedData_hamiltonian edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im) t x
  have : Finite (HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s)) :=
    selectedHeight_outgoing_finite G hRef upper hUpper edge WB
      (Fact.out (p := R < 1 / 8)) a (retained_seed_chords_finite hQ) s
  have hp0 (c : HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s)) :
      ∃ x, j₀ x = c.val chordStart :=
    Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₀ : _ → _) hRange₀ c.property.1)
  have hq0 (c : HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s)) :
      ∃ y, j₁ y = c.val chordStart := by
    obtain ⟨y, hy⟩ := Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₁ : _ → _) hRange₁ c.property.2.1)
    exact ⟨y, hy.trans
      (Native.Gluing.chord_constant_of_zeroHamiltonian (A₀ s) hZeroA c chordFinish)⟩
  choose x₀ hx₀ using hp0
  choose x₁ hx₁ using hq0
  have hEndK (c : HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s))
      (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      (t, j₀ (x₀ c)) ∉ frozenSet hQ W s := by
    rw [hx₀ c]
    exact hProtected c t
  obtain ⟨r, hr, η, hη, _hηr, hAll⟩ :=
    exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm
      (i := cobordismFixedBoundary_fullAmbientInclusion RD) (A := A₀ s)
      (NativeCylindricalAdmissible.form_isSymplectic RD)
      (stripData_freezeSmooth_compatible (A₀ s) 0)
      (lowerEmbedding_isLagrangian G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_isLagrangian edge hR s)
      (fun k : HilbertParameters × HilbertParameters ↦ retainedData hQ W k.1 s k.2)
      (fun k t x ↦ retainedData_hamiltonian_zero hQ W s k.1 k.2 t x)
      x₀ x₁ (fun c ↦ (hx₀ c).trans (hx₁ c).symm)
      (fun c ↦ retained_outgoing_tangent_isCompl G φ edge hR WB hRef upper hUpper a
        (retained_seed_endpoints hQ) s (x₀ c) (x₁ c) ((hx₀ c).trans (hx₁ c).symm))
      (fun k g ↦ ⟨(seedChordEquiv hRef upper hUpper
        (retainedFamily hQ W k.1 s) k.2 _ _).symm
          (chordMono hRange₀.subset hRange₁.subset g), hx₀ _⟩)
      (frozenSet_isClosed hQ W s) hEndK
      (fun k z hz ↦ retainedData_frozen_seed hQ W s k.1 k.2 z hz)
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη p b input output u
  let u' := stripMono hRange₀.symm.subset hRange₁.symm.subset u
  refine ⟨r, hr, (hAll (p, b) u').1, ?_⟩
  intro Fr hCommon hProf
  obtain ⟨T, C₀, hC⟩ := (hAll (p, b) u').2 Fr hCommon hProf
  obtain ⟨C, hC0, hCz, _hSymbol, hCd, hCF⟩ := hC δ hδ.le hδη
  exact ⟨T, C, hC0, hCz, hCd, hCF⟩

include hU in
private theorem incoming_productFrame_window (s : Finset E) (he : edge ∉ s) :
    ∃ η > (0 : ℝ), ProductFrameWindow hQ W
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) s η := by
  classical
  have hProtected (g : HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s))
      (t : ℝ) : (t, g.val chordStart) ∉ frozenSet hQ W s :=
    incomingChord_not_mem_frozenSet hQ W s hU (A₀ s)
      (fun r x ↦ actualSharedData_hamiltonian edge hRef upper hUpper s a
        (R * horizontalTraceRotation.im) r x) he g t chordStart
  let hprofile : ContDiff ℝ ∞ (WB).incomingProfile :=
    contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
  let j₀ := lowerEmbedding G φ edge (P (∅, false)) hprofile
  let j₁ := upperEmbedding edge hR s
  have hRange₀ : range j₀ = L₀ (WB).incomingProfile :=
    lowerEmbedding_range G φ edge (P (∅, false)) hprofile
  have hRange₁ : range j₁ = L₁ s := upperEmbedding_range edge hR s
  have hZeroA : ∀ t x, (A₀ s).hamiltonian (t, x) = 0 := fun t x ↦
    actualSharedData_hamiltonian edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im) t x
  have : Finite (HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s)) :=
    selectedHeight_incoming_finite G hRef upper hUpper edge WB
      (Fact.out (p := R < 1 / 8)) a (retained_seed_chords_finite hQ) s he
  have hp0 (c : HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s)) :
      ∃ x, j₀ x = c.val chordStart :=
    Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₀ : _ → _) hRange₀ c.property.1)
  have hq0 (c : HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s)) :
      ∃ y, j₁ y = c.val chordStart := by
    obtain ⟨y, hy⟩ := Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₁ : _ → _) hRange₁ c.property.2.1)
    exact ⟨y, hy.trans
      (Native.Gluing.chord_constant_of_zeroHamiltonian (A₀ s) hZeroA c chordFinish)⟩
  choose x₀ hx₀ using hp0
  choose x₁ hx₁ using hq0
  have hEndK (c : HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s))
      (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      (t, j₀ (x₀ c)) ∉ frozenSet hQ W s := by
    rw [hx₀ c]
    exact hProtected c t
  obtain ⟨r, hr, η, hη, _hηr, hAll⟩ :=
    exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm
      (i := cobordismFixedBoundary_fullAmbientInclusion RD) (A := A₀ s)
      (NativeCylindricalAdmissible.form_isSymplectic RD)
      (stripData_freezeSmooth_compatible (A₀ s) 0)
      (lowerEmbedding_isLagrangian G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_isLagrangian edge hR s)
      (fun k : HilbertParameters × HilbertParameters ↦ retainedData hQ W k.1 s k.2)
      (fun k t x ↦ retainedData_hamiltonian_zero hQ W s k.1 k.2 t x)
      x₀ x₁ (fun c ↦ (hx₀ c).trans (hx₁ c).symm)
      (fun c ↦ retained_incoming_tangent_isCompl G φ edge hR WB hRef upper hUpper a
        (retained_seed_endpoints hQ) s he (x₀ c) (x₁ c) ((hx₀ c).trans (hx₁ c).symm))
      (fun k g ↦ ⟨(seedChordEquiv hRef upper hUpper
        (retainedFamily hQ W k.1 s) k.2 _ _).symm
          (chordMono hRange₀.subset hRange₁.subset g), hx₀ _⟩)
      (frozenSet_isClosed hQ W s) hEndK
      (fun k z hz ↦ retainedData_frozen_seed hQ W s k.1 k.2 z hz)
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη p b input output u
  let u' := stripMono hRange₀.symm.subset hRange₁.symm.subset u
  refine ⟨r, hr, (hAll (p, b) u').1, ?_⟩
  intro Fr hCommon hProf
  obtain ⟨T, C₀, hC⟩ := (hAll (p, b) u').2 Fr hCommon hProf
  obtain ⟨C, hC0, hCz, _hSymbol, hCd, hCF⟩ := hC δ hδ.le hδη
  exact ⟨T, C, hC0, hCz, hCd, hCF⟩

/-- The selected aligned baseline IS the old end-family baseline. -/
theorem retainedBaseline_eq_memberSharedData
    (p : HilbertParameters) (s : Finset E) :
    CylindricalAlignedMembers.memberCylinder hQ W p s =
      CylindricalRegularity.Diagonal.memberSharedData (R := R)
        edge hRef upper hUpper a Q p s := by
  have hLower :
      NativeCylindricalAligned.actualCompactLower
        edge (CylindricalAlignedMembers.references hQ p) a =
      NativeCylindricalOriginalEnds.actualCompactLower
        edge hRef upper hUpper a :=
    NativeCylindricalAligned.actualCompactLower_eq edge
      (CylindricalAlignedMembers.references hQ p)
      (.seed hRef upper hUpper) rfl a
  have hEnds :
      NativeCylindricalAligned.actualCompactEnds
        edge (CylindricalAlignedMembers.references hQ p) s a =
      CylindricalRegularity.Diagonal.endsCompactData edge (Q.data p) s := by
    funext k
    simpa only [CylindricalAlignedMembers.memberFinalData,
      CylindricalRegularity.Diagonal.endsCompactData] using
        CylindricalAlignedMembers.memberCompactEnds_eq hQ p s k
  -- A local dependent-congruence helper avoids transporting only an
  -- unproved ACS equivalence through its compatibility proof.
  have data_congr
      {J J' : SmoothAlmostComplexStructure
        (NativeCylindricalReindex.compactModel edge)
        (NativeCylindricalReindex.Compact edge)}
      (hJ : (NativeCylindricalReindex.compactForm edge).Compatible J)
      (hJ' : (NativeCylindricalReindex.compactForm edge).Compatible J')
      (hJJ' : J = J')
      {ends ends' : Fin 3 → StripData (NativeCylindricalReindex.compactForm edge)}
      (hEE' : ends = ends') :
      NativeCylindricalEdgeFirst.data (RemainingDart edge) hJ ends
          (R * horizontalTraceRotation.im) =
        NativeCylindricalEdgeFirst.data (RemainingDart edge) hJ' ends'
          (R * horizontalTraceRotation.im) := by
    cases hJJ'
    cases hEE'
    rfl
  unfold CylindricalAlignedMembers.memberCylinder
    CylindricalRegularity.Diagonal.memberSharedData
    NativeCylindricalAligned.actualSharedData
    CylindricalRegularity.Diagonal.endsSharedData
  exact data_congr
    (NativeCylindricalAligned.actualCompactLower_compatible edge
      (CylindricalAlignedMembers.references hQ p) a)
    (NativeCylindricalOriginalEnds.actualCompactLower_compatible edge
      hRef upper hUpper a) hLower hEnds

/-- Exactly the retained family, now typed at the old proven-equal baseline.
All actual data fields are copied verbatim; only baseline proof fields change. -/
def retainedEndFamily (p : HilbertParameters) (s : Finset E) :
    NativeCylindricalAdmissible.Family (RemainingDart edge)
      (NativeCylindricalAdmissible.bufferedWindow W)
      (CylindricalRegularity.Diagonal.memberSharedData (R := R)
        edge hRef upper hUpper a Q p s) := by
  let family := CylindricalAlignedMembers.retainedFamily hQ W p s
  have hBase := retainedBaseline_eq_memberSharedData
    (hQ := hQ) (W := NativeCylindricalAdmissible.bufferedWindow W) p s
  exact {
    ambientOpen := family.ambientOpen
    ambientOpen_isOpen := family.ambientOpen_isOpen
    normalize := family.normalize
    normalize_smooth := family.normalize_smooth
    inclusion_mem := family.inclusion_mem
    normalize_inclusion := family.normalize_inclusion
    baseCoefficient := family.baseCoefficient
    support := family.support
    cutoff := family.cutoff
    radius := family.radius
    data := family.data
    base_valid := by
      intro q
      rw [← hBase]
      exact family.base_valid q
    base_eq := by
      intro q
      rw [← hBase]
      exact family.base_eq q
    cutoff_smooth := family.cutoff_smooth
    cutoff_range := family.cutoff_range
    cutoff_active := family.cutoff_active
    cutoff_support := family.cutoff_support
    radius_pos := family.radius_pos
    sameHamiltonian := by
      intro b
      rw [← hBase]
      exact family.sameHamiltonian b
    jointSmooth := family.jointSmooth
    coefficient := by
      intro b q
      rw [← hBase]
      exact family.coefficient b q
    frozen := by
      intro b q hq
      rw [← hBase]
      exact family.frozen b q hq }

/-- Actual selected data are definitionally unchanged, not merely isomorphic. -/
@[simp] theorem retainedEndFamily_data
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) :
    (retainedEndFamily (hQ := hQ) (W := W) p s).data b =
      CylindricalAlignedMembers.retainedData hQ W p s b := rfl

include hU in
/-- One every-certified-frame window for the actual retained families,
chosen before both parameters, all stages, both profiles and every strip. -/
theorem retained_productFrame_window :
    ∃ η > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ < η →
      ∀ (p : HilbertParameters) (s : Finset E) (b : HilbertParameters)
        {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
        (_hprof : profile = (WB).outgoingProfile ∨
          (profile = (WB).incomingProfile ∧ edge ∉ s))
        {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ profile) (L₁ s)}
        (u : Strip (retainedData hQ W p s b) input output),
        ProductFrameFredholmAt RD (retainedData hQ W p s b)
          (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
          (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
          (upperEmbedding_range edge hR s) u δ := by
  classical
  choose ηout hηout hout using (fun s : Finset E ↦ outgoing_productFrame_window hQ W hU s)
  let ProperStage := {s : Finset E // edge ∉ s}
  let : Nonempty ProperStage := ⟨⟨∅, Finset.notMem_empty edge⟩⟩
  choose ηin hηin hin using
    (fun s : ProperStage ↦ incoming_productFrame_window hQ W hU s.val s.property)
  let capOut := Finset.univ.inf' (Finset.univ_nonempty (α := Finset E)) ηout
  let capIn := Finset.univ.inf' (Finset.univ_nonempty (α := ProperStage)) ηin
  have hOut : 0 < capOut := (Finset.lt_inf'_iff _).2 fun s _ ↦ hηout s
  have hIn : 0 < capIn := (Finset.lt_inf'_iff _).2 fun s _ ↦ hηin s
  refine ⟨min capOut capIn, lt_min hOut hIn, ?_⟩
  intro δ hδ hδcap p s b profile hprofile hprof input output u
  rcases hprof with h | ⟨h, he⟩
  · subst profile
    exact hout s δ hδ
      ((hδcap.trans_le (min_le_left _ _)).trans_le
        (Finset.inf'_le ηout (Finset.mem_univ s))) p b u
  · subst profile
    let t : ProperStage := ⟨s, he⟩
    exact hin t δ hδ
      ((hδcap.trans_le (min_le_right _ _)).trans_le
        (Finset.inf'_le ηin (Finset.mem_univ t))) p b u

include hU in
/-- The actual retained family supplies the full joint-frame hypothesis
of the diagonal assembly, without assuming that hypothesis or changing data. -/
theorem retained_endsJointFredholm :
    EndsJointFredholm G φ edge hRef upper hUpper hR W a Q.data
      (retainedEndFamily (hQ := hQ) (W := W)) := by
  obtain ⟨η, hη, hAll⟩ := retained_productFrame_window hQ W hU
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη p s b profile hprofile hprof input output u
  exact hAll δ hδ hδη p s b hprofile hprof u

include hU in
/-- Full diagonal regularity for the SAME retained member families. One
cap is chosen before p,b and the weight; end regularity is the original
implication premise. Both original profiles and every required stage and
native strip are covered, with literal original data and embedding branes. -/
theorem retainedDiagonalTransfer :
    EndsDiagonalTransfer G φ edge hRef upper hUpper hR W a Q.data
      (retainedEndFamily (hQ := hQ) (W := W)) :=
  endsDiagonalTransfer_of_fredholm_correspondence G φ edge hRef upper hUpper hR W a
    Q.data (retainedEndFamily (hQ := hQ) (W := W))
    (retained_endsJointFredholm hQ W hU)
    (Correspondence.endsCorrespondence_of_hamiltonian G φ edge hRef upper hUpper hR W a
      Q.data (retainedEndFamily (hQ := hQ) (W := W)) Q.sameHamiltonian)

end JainFirst.Pairwise.NativeCylindricalRetainedDiagonal
