module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonBoundary
public import JainFirst.Pairwise.NativeContinuationConfinement
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
public import JainFirst.Pairwise.NativeRelativeContinuationWindows
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonRetained
import all JainFirst.Floer.ContinuationCore

/-!
# Actual confinement and a free visit for the translated moving family

All data are over the same retained member and the same two selected
comparison families. Relative parameters are supported in the translated
comparison cores. Avoiding the free target region on their union kills
every Hamiltonian vector field along the strip. The original tight planar
barrier then contradicts that avoidance. This proves an actual free visit
without adding a solution-dependent premise.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeContinuationConfinement
  JainFirst.Pairwise.NativeFloerConfinement
  JainFirst.Pairwise.NativePlanarBarrier
  JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000


local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) {s : Finset E} {p b : HilbertParameters}

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Compact" => NativeCylindricalReindex.Compact edge
local notation "Icompact" => NativeCylindricalReindex.compactModel edge
local notation "Iedge" => NativeCylindricalAdmissible.Model RD
local notation "Medge" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Λ" => HilbertParameters

variable {forward : Bool}
  (Kfirst : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : Λ)


local notation "ρ" => Complex.equivRealProdCLM

omit [Fintype V] [Fact (R < 1 / 8)] in
/-- Uniform boundary estimates for every literal round-trip lower graph. -/
theorem lowerTrack_window_bounds {T : ℝ} (hT : 0 ≤ T)
    {R_w B_w : ℝ} (hRw : ((NativeCylindricalAdmissible.bufferedWindow W)).C + 2 ≤ R_w) (hBw : ((NativeCylindricalAdmissible.bufferedWindow W)).H ≤ B_w) :
    ∀ (d : ChordInterval) (x : Medge),
      x ∈ lowerTrack G edge hRef upper hUpper ((NativeCylindricalAdmissible.bufferedWindow W)) a forward T d →
      |(NativeCylindricalEdgeFirst.planarProjection RD x).im| ≤ B_w ∧
        (R_w < |(NativeCylindricalEdgeFirst.planarProjection RD x).re| →
          (NativeCylindricalEdgeFirst.planarProjection RD x).im ∈
            ({((NativeCylindricalAdmissible.bufferedWindow W)).H, -((NativeCylindricalAdmissible.bufferedWindow W)).H, 0, 8 * R * GraphTrace.horizontalTraceRotation.im,
              -4 * R * GraphTrace.horizontalTraceRotation.im} : Finset ℝ)) := by
  intro d x hx
  rcases hx with ⟨⟨y, hy⟩, _⟩
  have hre : (NativeCylindricalEdgeFirst.planarProjection RD x).re = y := by
    change x.1.1.re = y
    rw [← hy]
    rfl
  have him : (NativeCylindricalEdgeFirst.planarProjection RD x).im =
      profile ((NativeCylindricalAdmissible.bufferedWindow W)) forward T d y := by
    change x.1.1.im = _
    rw [← hy]
    rfl
  rw [hre, him]
  refine ⟨(profile_bound ((NativeCylindricalAdmissible.bufferedWindow W)) forward hT d y).trans hBw, fun hgt ↦ ?_⟩
  have hgt' : ((NativeCylindricalAdmissible.bufferedWindow W)).C + 2 < |y| := hRw.trans_lt hgt
  rcases lt_abs.1 hgt' with hpos | hneg
  · rw [(profile_horizontal_tails ((NativeCylindricalAdmissible.bufferedWindow W)) forward T d).2 y hpos.le]
    simp
  · rw [(profile_horizontal_tails ((NativeCylindricalAdmissible.bufferedWindow W)) forward T d).1 y (by linarith)]
    simp

/-- The entire actual selected structure is retained, including in the
central target region where no planar splitting is imposed. -/
theorem translatedData_selected_structure (T : ℝ) (c : Λ × Λ) :
    (translatedData Kfirst.family Ksecond.family bfirst bsecond T c).complexStructure =
      (Kfirst.family.data bfirst).complexStructure := by
  exact (translatedData_sameComplexStructure Kfirst.family Ksecond.family
    bfirst bsecond T c).trans (Kfirst.family.sameComplexStructure bfirst).symm

theorem translatedData_selected_exterior_split (T : ℝ) (c : Λ × Λ) (z : ℝ × ℝ)
    (x : Medge) (v : TangentSpace Iedge x)
    (hx : x.1.1 ∉ window (((NativeCylindricalAdmissible.bufferedWindow W)).C + 2) ((NativeCylindricalAdmissible.bufferedWindow W)).H) :
    mvfderiv Iedge (NativeCylindricalEdgeFirst.planarProjection RD) x
      ((translatedData Kfirst.family Ksecond.family bfirst bsecond T c).complexStructure.tangentEndomorphism (z, x) v) =
      Complex.I * mvfderiv Iedge (NativeCylindricalEdgeFirst.planarProjection RD) x v := by
  rw [translatedData_selected_structure hQ W Kfirst Ksecond bfirst bsecond]
  exact Kfirst.planar_split_J bfirst z x v hx

/-- Both translated scalar perturbations have the same original compact
target support. This statement includes all relative parameters. -/
theorem translatedData_selected_zero_X (T : ℝ) (c : Λ × Λ) (z : ℝ × ℝ)
    (x : Medge)
    (hx : x ∈ closure ((cylindricalCompactPerturbationRegion edge (NativeCylindricalAdmissible.bufferedWindow W))ᶜ)) :
    (NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
      (fun y ↦ (translatedData Kfirst.family Ksecond.family bfirst bsecond T c).hamiltonian
        (z, y)) x = 0 := by
  rcases z with ⟨r, t⟩
  apply data_zero_X_of_perturbations Kfirst.family Ksecond.family
    (shiftedParameter bfirst T c.1) (shiftedParameter bsecond T c.2)
    (retainedData_hamiltonian_zero hQ W s p b)
  · exact Kfirst.family.hamiltonianVectorField_perturbation_zero _ _ _ (Or.inr hx)
  · exact Ksecond.family.hamiltonianVectorField_perturbation_zero _ _ _ (Or.inr hx)

/-- Every full native strip is confined in the same original compact target
window for all nonnegative necks and all pairs of relative parameters. -/
theorem translatedData_uniform_confinement {T : ℝ} (hT : 0 ≤ T) (c : Λ × Λ)
    {input output : HamiltonianChord (retainedData hQ W p s b)
      (movingLowerTrack G edge hRef upper hUpper ((NativeCylindricalAdmissible.bufferedWindow W)) a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip
      (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (lowerTrack G edge hRef upper hUpper ((NativeCylindricalAdmissible.bufferedWindow W)) a forward T)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ∀ q : ChordInterval × ChordInterval,
      NativeCylindricalEdgeFirst.planarProjection RD (u.map q) ∈
        cylindricalConfinementWindow ((NativeCylindricalAdmissible.bufferedWindow W)) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : RD, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  obtain ⟨hCh, _, hUp⟩ := boundary_window_bounds G edge hRef upper hUpper hR
    ((NativeCylindricalAdmissible.bufferedWindow W)) s a forward (retainedData hQ W p s b) (retainedData_hamiltonian_zero hQ W s p b)
    (R_w := ((NativeCylindricalAdmissible.bufferedWindow W)).C + 3) (B_w := ((NativeCylindricalAdmissible.bufferedWindow W)).H + 1) (by linarith) (by linarith)
  exact native_continuation_mem_window (NativeCylindricalEdgeFirst.planarProjection RD) u
    (((NativeCylindricalAdmissible.bufferedWindow W)).C + 3) (((NativeCylindricalAdmissible.bufferedWindow W)).H + 1)
    {((NativeCylindricalAdmissible.bufferedWindow W)).H, -((NativeCylindricalAdmissible.bufferedWindow W)).H, 0, 8 * R * GraphTrace.horizontalTraceRotation.im,
      -4 * R * GraphTrace.horizontalTraceRotation.im}
    (hCh chordStart (Or.inl rfl) input)
    (hCh chordStart (Or.inl rfl) output)
    (lowerTrack_window_bounds W hT (by linarith) (by linarith))
    (fun _ x hx ↦ hUp x hx)
    (fun z x hx v ↦ translatedData_selected_exterior_split hQ W Kfirst Ksecond
      bfirst bsecond T c z x v (by
        intro hsmall
        exact hx (interior_subset
          (tight_window_subset_interior_confinement ((NativeCylindricalAdmissible.bufferedWindow W)) hsmall))))
    (fun z x hx ↦ by
      rw [translatedData_selected_zero_X hQ W Kfirst Ksecond bfirst bsecond
        T c z x (subset_closure hx), map_zero])

/-- Every solution has an open free visit in the union of the two actual
translated perturbation supports. No visit hypothesis is assumed. -/
theorem translatedData_free_region_visit {T : ℝ} (hT : 0 ≤ T) (c : Λ × Λ)
    {input output : HamiltonianChord (retainedData hQ W p s b)
      (movingLowerTrack G edge hRef upper hUpper ((NativeCylindricalAdmissible.bufferedWindow W)) a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip
      (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (lowerTrack G edge hRef upper hUpper ((NativeCylindricalAdmissible.bufferedWindow W)) a forward T)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ∃ W_u : Set ℂ, IsOpen W_u ∧ W_u.Nonempty ∧ W_u ⊆ translatedSourceCore T ∧
      ∀ z ∈ W_u, stripMap u.map (ρ z) ∈ cylindricalOpenPerturbationRegion edge (NativeCylindricalAdmissible.bufferedWindow W) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : RD, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  let W_u : Set ℂ := translatedSourceCore T ∩
    (fun z : ℂ ↦ stripMap u.map (ρ z)) ⁻¹' cylindricalOpenPerturbationRegion edge (NativeCylindricalAdmissible.bufferedWindow W)
  have hW_open : IsOpen W_u :=
    (isOpen_translatedSourceCore T).inter
      ((isOpen_cylindricalOpenPerturbationRegion edge (NativeCylindricalAdmissible.bufferedWindow W)).preimage
        (u.continuous_stripMap.comp (ρ).continuous))
  refine ⟨W_u, hW_open, ?_, inter_subset_left, fun z hz ↦ hz.2⟩
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  have hAvoid : ∀ z ∈ translatedSourceCore T,
      stripMap u.map (ρ z) ∉ cylindricalOpenPerturbationRegion edge (NativeCylindricalAdmissible.bufferedWindow W) := by
    intro z hz hmem
    have : z ∈ W_u := ⟨hz, hmem⟩
    rw [hEmpty] at this
    exact this
  have hX0 : ∀ z : ℂ,
      (NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
        (fun y ↦
          (translatedData Kfirst.family Ksecond.family bfirst bsecond T c).hamiltonian
            ((z.re, z.im), y))
        (stripMap u.map (z.re, z.im)) = 0 := by
    intro z
    apply data_zero_X_of_perturbations Kfirst.family Ksecond.family
      (shiftedParameter bfirst T c.1) (shiftedParameter bsecond T c.2)
      (retainedData_hamiltonian_zero hQ W s p b)
    · apply Kfirst.family.hamiltonianVectorField_perturbation_zero
      by_cases hz : z + (T : ℂ) ∈ sourceCore
      · exact Or.inr
          (compl_cylindricalOpen_subset_closure_compl_compact edge (NativeCylindricalAdmissible.bufferedWindow W)
            (hAvoid z (Or.inl hz)))
      · refine Or.inl ?_
        rintro ⟨z', hz', heq⟩
        have hρ : ρ z' = ρ (z + (T : ℂ)) := by
          simpa using heq
        exact hz (((ρ).injective hρ) ▸ hz')
    · apply Ksecond.family.hamiltonianVectorField_perturbation_zero
      by_cases hz : z - (T : ℂ) ∈ sourceCore
      · exact Or.inr
          (compl_cylindricalOpen_subset_closure_compl_compact edge (NativeCylindricalAdmissible.bufferedWindow W)
            (hAvoid z (Or.inr hz)))
      · refine Or.inl ?_
        rintro ⟨z', hz', heq⟩
        have hρ : ρ z' = ρ (z - (T : ℂ)) := by
          simpa using heq
        exact hz (((ρ).injective hρ) ▸ hz')
  let O : Set ℂ := Complex.im ⁻¹' Ioo (0 : ℝ) 1 ∩
    complexStripMap (projectedMap (NativeCylindricalEdgeFirst.planarProjection RD) u) ⁻¹'
      (window (((NativeCylindricalAdmissible.bufferedWindow W)).C + 2) ((NativeCylindricalAdmissible.bufferedWindow W)).H)ᶜ
  have hO : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_im).inter
    ((isCompact_window (((NativeCylindricalAdmissible.bufferedWindow W)).C + 2) ((NativeCylindricalAdmissible.bufferedWindow W)).H).isClosed.isOpen_compl.preimage
      (continuous_complexStripMap
        (projectedMap (NativeCylindricalEdgeFirst.planarProjection RD) u)))
  have hHolExterior : DifferentiableOn ℂ
      (complexStripMap (projectedMap (NativeCylindricalEdgeFirst.planarProjection RD) u)) O := by
    intro z hz
    refine (projectedMap_differentiableAt (NativeCylindricalEdgeFirst.planarProjection RD) u hz.1
      (fun v ↦ translatedData_selected_exterior_split hQ W Kfirst Ksecond bfirst bsecond
        T c (z.re, z.im) (stripMap u.map (z.re, z.im)) v hz.2) ?_).differentiableWithinAt
    rw [hX0 z, map_zero]
  obtain ⟨hCh, _, hUp⟩ := boundary_window_bounds G edge hRef upper hUpper hR
    ((NativeCylindricalAdmissible.bufferedWindow W)) s a forward (retainedData hQ W p s b) (retainedData_hamiltonian_zero hQ W s p b)
    (R_w := ((NativeCylindricalAdmissible.bufferedWindow W)).C + 2) (B_w := ((NativeCylindricalAdmissible.bufferedWindow W)).H) le_rfl le_rfl
  have hTight : ∀ q : ChordInterval × ChordInterval,
      NativeCylindricalEdgeFirst.planarProjection RD (u.map q) ∈
        window (((NativeCylindricalAdmissible.bufferedWindow W)).C + 2) ((NativeCylindricalAdmissible.bufferedWindow W)).H := by
    apply compactified_mem_window
      (projectedMap (NativeCylindricalEdgeFirst.planarProjection RD) u)
      (((NativeCylindricalAdmissible.bufferedWindow W)).C + 2) ((NativeCylindricalAdmissible.bufferedWindow W)).H
      {((NativeCylindricalAdmissible.bufferedWindow W)).H, -((NativeCylindricalAdmissible.bufferedWindow W)).H, 0, 8 * R * GraphTrace.horizontalTraceRotation.im,
        -4 * R * GraphTrace.horizontalTraceRotation.im}
    · intro t
      change NativeCylindricalEdgeFirst.planarProjection RD (u.map (chordStart, t)) ∈ _
      rw [u.atOutput]
      exact hCh chordStart (Or.inl rfl) output t
    · intro t
      change NativeCylindricalEdgeFirst.planarProjection RD (u.map (chordFinish, t)) ∈ _
      rw [u.atInput]
      exact hCh chordStart (Or.inl rfl) input t
    · exact fun d ↦ lowerTrack_window_bounds W hT le_rfl le_rfl d _ (u.atLower d)
    · exact fun d ↦ hUp _ (u.atUpper d)
    · intro z hz hzW
      exact hHolExterior.analyticAt (hO.mem_nhds ⟨hz, hzW⟩)
  obtain ⟨z₀, hz₀⟩ := translatedSourceCore_nonempty T
  have hmem : stripMap u.map (ρ z₀) ∈ cylindricalOpenPerturbationRegion edge (NativeCylindricalAdmissible.bufferedWindow W) :=
    tight_window_subset_interior_confinement ((NativeCylindricalAdmissible.bufferedWindow W))
      (hTight (stripParameter z₀.re, chordParameter z₀.im))
  exact hAvoid z₀ hz₀ hmem

/-- One of the two original translated direction families alone has a
nonempty open visit; this is the local window needed by density transfer. -/
theorem translatedData_one_core_visit {T : ℝ} (hT : 0 ≤ T) (c : Λ × Λ)
    {input output : HamiltonianChord (retainedData hQ W p s b)
      (movingLowerTrack G edge hRef upper hUpper ((NativeCylindricalAdmissible.bufferedWindow W)) a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip
      (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (lowerTrack G edge hRef upper hUpper ((NativeCylindricalAdmissible.bufferedWindow W)) a forward T)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    ∃ (left : Bool) (W_u : Set ℂ),
      IsOpen W_u ∧ W_u.Nonempty ∧
      W_u ⊆ (fun z : ℂ ↦ if left then z + (T : ℂ) else z - (T : ℂ)) ⁻¹' sourceCore ∧
      ∀ z ∈ W_u, stripMap u.map (ρ z) ∈ cylindricalOpenPerturbationRegion edge (NativeCylindricalAdmissible.bufferedWindow W) := by
  obtain ⟨W_u, hOpen, hNe, hSub, hMap⟩ :=
    translatedData_free_region_visit hQ W Kfirst Ksecond bfirst bsecond hT c u
  obtain ⟨z, hz⟩ := hNe
  rcases hSub hz with hleft | hright
  · refine ⟨true, W_u ∩ (fun w : ℂ ↦ w + (T : ℂ)) ⁻¹' sourceCore,
      hOpen.inter (isOpen_sourceCore.preimage (continuous_id.add continuous_const)),
      ⟨z, hz, hleft⟩, ?_, ?_⟩
    · intro w hw
      exact hw.2
    · exact fun w hw ↦ hMap w hw.1
  · refine ⟨false, W_u ∩ (fun w : ℂ ↦ w - (T : ℂ)) ⁻¹' sourceCore,
      hOpen.inter (isOpen_sourceCore.preimage (continuous_id.sub continuous_const)),
      ⟨z, hz, hright⟩, ?_, ?_⟩
    · intro w hw
      exact hw.2
    · exact fun w hw ↦ hMap w hw.1

end JainFirst.Pairwise.NativeRelativeContinuationMoving

