module

public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonBoundary
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Construct comparisons without changing the selected complex structure

The Hamiltonian parameter family keeps the supplied zero-Hamiltonian datum
on both exact collars.  Its complex structure remains the supplied one on
the entire cylinder.  Exterior splitting suffices for the confinement proof.
If a solution avoided the free target region on the source core, its auxiliary
Hamiltonian would vanish along the whole map; the tighter exterior barrier
then forces it into that free target region, a contradiction.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeContinuationConfinement JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.NativePlanarBarrier
  JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Λ" => HilbertParameters
local notation "ρ" => Complex.equivRealProdCLM

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "M_cyl" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I_cyl" =>
  ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD)

/-- Construct the two-direction comparison at any literal zero-Hamiltonian
cylindrical datum with the exterior split required by the common window. -/
theorem exists_family
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (a_cyl : Dart E → Vec3)
    (A : StripData (NativeCylindricalEdgeFirst.edgeForm RD)) (forward : Bool)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (hSplit : ExteriorSplit W A) :
    Nonempty (Family G φ edge hRef upper hUpper hR W s a_cyl A forward) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : RD, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  let D₀ := ContinuationData.ofStripData A
  have hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  -- Build smooth target cutoff `χ_target p = χ_ℂ (planarProjection p)` with support `O_target`.
  obtain ⟨χ_ℂ, hχC_supp, hχC_smooth, _⟩ :=
    (isOpen_interior : IsOpen (interior (cylindricalConfinementWindow W))).exists_contDiff_support_eq
      (n := (⊤ : ℕ∞))
  let χ_target : M_cyl → ℝ := fun p ↦ χ_ℂ (NativeCylindricalEdgeFirst.planarProjection RD p)
  have hχT_smooth : ContMDiff I_cyl 𝓘(ℝ) ∞ χ_target :=
    hχC_smooth.contMDiff.comp (NativeCylindricalEdgeFirst.planarProjection RD).contMDiff
  have hχT_supp : Function.support χ_target = cylindricalOpenPerturbationRegion edge W := by
    ext p
    change χ_ℂ (NativeCylindricalEdgeFirst.planarProjection RD p) ≠ 0 ↔
      NativeCylindricalEdgeFirst.planarProjection RD p ∈ interior (cylindricalConfinementWindow W)
    rw [← hχC_supp]
    rfl
  obtain ⟨fam⟩ := exists_admissibleContinuationFamily
    (hω := hω)
    (ι := cylAmbientInclusion edge)
    (normalize := cylAmbientNormalize edge)
    (U := cylAmbientOpen (E := E))
    (hU := isOpen_cylAmbientOpen (E := E))
    (hι := contMDiff_cylAmbientInclusion edge)
    (hN := contMDiffOn_cylAmbientNormalize edge)
    (hdom := mapsTo_cylAmbientInclusion edge)
    (hleft := leftInverse_cylAmbientNormalize edge)
    (D₀ := D₀) (P_minus := A) (P_plus := A)
    (hNeg := exactOnStripData_ofStripData A (Iic 0))
    (hPos := exactOnStripData_ofStripData A (Ici 1))
    (O_target := cylindricalOpenPerturbationRegion edge W)
    (K_target := cylindricalCompactPerturbationRegion edge W)
    (hO := isOpen_cylindricalOpenPerturbationRegion edge W)
    (hK := isCompact_cylindricalCompactPerturbationRegion edge W)
    (hOK := preimage_mono interior_subset)
    (χ_target := χ_target) (hχT := hχT_smooth) (hχT_supp := hχT_supp)
  have hLowerSliceSmooth (c : ChordInterval) : ContDiff ℝ ∞ (movingProfile W forward c) :=
    contDiff_cylindricalTestProfiles_moving W.C W.H (movingBoundaryClock forward c)
  have hPlanarJ : ∀ (b : Λ) (z : ℝ × ℝ) (p : M_cyl) (v : TangentSpace I_cyl p),
      p.1.1 ∉ window (W.C + 2) W.H →
      mvfderiv _ (NativeCylindricalEdgeFirst.planarProjection RD) p
        ((fam.data b).complexStructure.tangentEndomorphism (z, p) v) =
        Complex.I * mvfderiv _ (NativeCylindricalEdgeFirst.planarProjection RD) p v := by
    intro b z p v hp
    rw [fam.sameComplexStructure b]
    change mvfderiv _ (NativeCylindricalEdgeFirst.planarProjection RD) p
      (A.complexStructure.tangentEndomorphism (z.2, p) v) = _
    exact hSplit z.2 p hp v
  have hDataX_eq (b : Λ) (z : ℝ × ℝ) (p : M_cyl) :
      (NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
        (fun y ↦ (fam.data b).hamiltonian (z, y)) p =
      (-1 : ℝ) • (NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
        (fun y ↦ fam.perturbation b (z, y)) p := by
    have hfun : (fun y : M_cyl ↦ (fam.data b).hamiltonian (z, y)) =
        (-1 : ℝ) • (fun y : M_cyl ↦ fam.perturbation b (z, y)) := by
      funext y
      rw [fam.data_def b]
      simp only [ContinuationData.perturbHamiltonian_apply, Pi.smul_apply, smul_eq_mul]
      have hD0_zero : D₀.hamiltonian (z, y) = 0 := hZero z.2 y
      rw [hD0_zero]
      ring
    rw [hfun, SmoothTwoForm.hamiltonianVectorField_const_smul]
  have hExtX : ∀ (b : Λ) (z : ℝ × ℝ) (p : M_cyl),
      NativeCylindricalEdgeFirst.planarProjection RD p ∉ cylindricalConfinementWindow W →
        (NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
          (fun y ↦ (fam.data b).hamiltonian (z, y)) p = 0 := by
    intro b z p hp
    rw [hDataX_eq]
    have hcl : p ∈ closure ((cylindricalCompactPerturbationRegion edge W)ᶜ) :=
      subset_closure hp
    rw [fam.hamiltonianVectorField_perturbation_zero b z p (Or.inr hcl), smul_zero]
  refine ⟨⟨fam, ?_, ?_, hLowerSliceSmooth, ?_, upperBrane_support edge hR s, hPlanarJ, hExtX, ?_, ?_⟩⟩
  · -- `lower_negative_collar`
    intro c hc
    have hclk : movingBoundaryClock forward c = if forward then 0 else 1 := by
      rcases hc with rfl | ⟨r, hr, rfl⟩
      · exact movingBoundaryClock_chordStart forward
      · exact movingBoundaryClock_nonpos forward hr
    cases forward with
    | true =>
      simp only [ite_true] at hclk ⊢
      have hprof : movingProfile W true c = W.outgoingProfile := by
        funext x; simp [movingProfile, hclk, PlanarGraphContinuation.height]
      rw [movingLowerTrack, hprof, lowerBrane_support]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hclk ⊢
      have hprof : movingProfile W false c = W.incomingProfile := by
        funext x; simp [movingProfile, hclk, PlanarGraphContinuation.height]
      rw [movingLowerTrack, hprof, lowerBrane_support]
      rfl
  · -- `lower_positive_collar`
    intro c hc
    have hclk : movingBoundaryClock forward c = if forward then 1 else 0 := by
      rcases hc with rfl | ⟨r, hr, rfl⟩
      · exact movingBoundaryClock_chordFinish forward
      · exact movingBoundaryClock_one_le forward hr
    cases forward with
    | true =>
      simp only [ite_true] at hclk ⊢
      have hprof : movingProfile W true c = W.incomingProfile := by
        funext x; simp [movingProfile, hclk, PlanarGraphContinuation.height]
      rw [movingLowerTrack, hprof, lowerBrane_support]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hclk ⊢
      have hprof : movingProfile W false c = W.outgoingProfile := by
        funext x; simp [movingProfile, hclk, PlanarGraphContinuation.height]
      rw [movingLowerTrack, hprof, lowerBrane_support]
      rfl
  · -- `lower_slice_support`
    intro c
    rw [lowerBrane_support]
    rfl
  · -- `uniform_confinement`
    intro b input output u
    obtain ⟨hCh, hLow, hUp⟩ := boundary_window_bounds G edge hRef upper hUpper hR W s
      a_cyl forward A hZero (R_w := W.C + 3) (B_w := W.H + 1) (by linarith) (by linarith)
    exact native_continuation_mem_window (NativeCylindricalEdgeFirst.planarProjection RD) u
      (W.C + 3) (W.H + 1)
      {W.H, -W.H, 0, 8 * R * GraphTrace.horizontalTraceRotation.im,
        -4 * R * GraphTrace.horizontalTraceRotation.im}
      (hCh chordFinish (Or.inr rfl) input)
      (hCh chordStart (Or.inl rfl) output)
      hLow
      (fun _ p hp ↦ hUp p hp)
      (fun z p hp v ↦ hPlanarJ b z p v (by
        intro hsmall
        exact hp (interior_subset (tight_window_subset_interior_confinement W hsmall))))
      (fun z p hp ↦ by rw [hExtX b z p hp, map_zero])
  · -- `free_region_visit`
    intro b input output u
    let W_u : Set ℂ := sourceCore ∩
      (fun z : ℂ ↦ stripMap u.map (ρ z)) ⁻¹' cylindricalOpenPerturbationRegion edge W
    have hW_open : IsOpen W_u :=
      isOpen_sourceCore.inter
        ((isOpen_cylindricalOpenPerturbationRegion edge W).preimage
          (u.continuous_stripMap.comp (ρ).continuous))
    refine ⟨W_u, hW_open, ?_, inter_subset_left, fun z hz ↦ hz.2⟩
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hAvoid : ∀ z ∈ sourceCore,
        stripMap u.map (ρ z) ∉ cylindricalOpenPerturbationRegion edge W := by
      intro z hz hmem
      have : z ∈ W_u := ⟨hz, hmem⟩
      rw [hEmpty] at this
      exact this
    -- Avoidance kills the auxiliary Hamiltonian along the entire strip.  Its
    -- projection need only be holomorphic outside the tight rectangle; the
    -- selected central complex structure is never replaced by a split one.
    let O : Set ℂ := Complex.im ⁻¹' Ioo (0 : ℝ) 1 ∩
      complexStripMap (projectedMap (NativeCylindricalEdgeFirst.planarProjection RD) u) ⁻¹'
        (window (W.C + 2) W.H)ᶜ
    have hO : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_im).inter
      ((isCompact_window (W.C + 2) W.H).isClosed.isOpen_compl.preimage
        (continuous_complexStripMap (projectedMap
          (NativeCylindricalEdgeFirst.planarProjection RD) u)))
    have hHolExterior : DifferentiableOn ℂ
        (complexStripMap (projectedMap (NativeCylindricalEdgeFirst.planarProjection RD) u)) O := by
      intro z hz
      refine (projectedMap_differentiableAt (NativeCylindricalEdgeFirst.planarProjection RD) u hz.1
        (fun v ↦ hPlanarJ b (z.re, z.im) (stripMap u.map (z.re, z.im)) v hz.2)
        ?_).differentiableWithinAt
      rw [hDataX_eq]
      have hX0 : (NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
          (fun y ↦ fam.perturbation b ((z.re, z.im), y)) (stripMap u.map (z.re, z.im)) = 0 := by
        by_cases hzs : z ∈ sourceCore
        · have hcl : stripMap u.map (z.re, z.im) ∈
              closure ((cylindricalCompactPerturbationRegion edge W)ᶜ) :=
            compl_cylindricalOpen_subset_closure_compl_compact edge W (hAvoid z hzs)
          exact fam.hamiltonianVectorField_perturbation_zero b (z.re, z.im) _ (Or.inr hcl)
        · have hnot : ((z.re, z.im) : ℝ × ℝ) ∉ ρ '' sourceCore := by
            rintro ⟨z', hz', heq⟩
            have : z' = z := (ρ).injective heq
            exact hzs (this ▸ hz')
          exact fam.hamiltonianVectorField_perturbation_zero b (z.re, z.im) _ (Or.inl hnot)
      rw [hX0, smul_zero, map_zero]
    -- Exterior holomorphicity is exactly what the tight-window barrier needs.
    obtain ⟨hCh, hLow, hUp⟩ := boundary_window_bounds G edge hRef upper hUpper hR W s
      a_cyl forward A hZero (R_w := W.C + 2) (B_w := W.H) le_rfl le_rfl
    have hTight : ∀ p : ChordInterval × ChordInterval,
        NativeCylindricalEdgeFirst.planarProjection RD (u.map p) ∈ window (W.C + 2) W.H := by
      apply compactified_mem_window
        (projectedMap (NativeCylindricalEdgeFirst.planarProjection RD) u) (W.C + 2) W.H
        {W.H, -W.H, 0, 8 * R * GraphTrace.horizontalTraceRotation.im,
          -4 * R * GraphTrace.horizontalTraceRotation.im}
      · intro t
        change NativeCylindricalEdgeFirst.planarProjection RD (u.map (chordStart, t)) ∈ _
        rw [u.atOutput]
        exact hCh chordStart (Or.inl rfl) output t
      · intro t
        change NativeCylindricalEdgeFirst.planarProjection RD (u.map (chordFinish, t)) ∈ _
        rw [u.atInput]
        exact hCh chordFinish (Or.inr rfl) input t
      · exact fun c ↦ hLow c _ (u.atLower c)
      · exact fun c ↦ hUp _ (u.atUpper c)
      · intro z hz hzW
        exact hHolExterior.analyticAt (hO.mem_nhds ⟨hz, hzW⟩)
    let z₀ : ℂ := ⟨1 / 2, 1 / 2⟩
    have hz₀ : z₀ ∈ sourceCore := by norm_num [sourceCore, z₀]
    have hmem : stripMap u.map (ρ z₀) ∈ cylindricalOpenPerturbationRegion edge W :=
      tight_window_subset_interior_confinement W
        (hTight (stripParameter (1 / 2), chordParameter (1 / 2)))
    exact hAvoid z₀ hz₀ hmem

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
