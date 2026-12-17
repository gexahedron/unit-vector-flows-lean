module

public import JainFirst.Floer.Disc
public import JainFirst.Floer.DiscAnalysis
public import JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Sphere
import all JainFirst.Floer.Disc
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.V4.PairExistence.ChordFlowFamily
import all JainFirst.Floer.V4.PairExistence.ChordFlowEnergy
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Transport of actual bubbles through a Hamiltonian time map

A smooth diffeomorphism transports discs and spheres with their holomorphic
equations, including the labelled disc boundary and the point at infinity.
Their symplectic areas are the areas for the pulled-back form.
The frozen family of a straightened native strip is precisely the pullback of
the original frozen family by the actual Hamiltonian time map.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

section DiscTransport

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {L : Set M} {K : Set N}

/-- The literal composition of a disc with a smooth target diffeomorphism. -/
@[expose]
def Disc.mapDiffeomorph (φ : M ≃ₘ⟮I, I'⟯ N) (hφ : MapsTo φ L K) (u : Disc I L) :
    Disc I' K where
  toFun := φ ∘ u
  smooth := φ.contMDiff.comp_contMDiffOn u.smooth
  boundary := hφ.comp u.boundary

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] [IsManifold I' ∞ N] in
@[simp]
theorem Disc.mapDiffeomorph_apply (φ : M ≃ₘ⟮I, I'⟯ N) (hφ : MapsTo φ L K)
    (u : Disc I L) (z : ℂ) : u.mapDiffeomorph φ hφ z = φ (u z) := rfl

/-- Pulling back the target structure is exactly the equation needed before transport. -/
theorem Disc.isHolomorphic_mapDiffeomorph (φ : M ≃ₘ⟮I, I'⟯ N)
    (hφ : MapsTo φ L K) {u : Disc I L} {J : SmoothAlmostComplexStructure I' N}
    (hu : u.IsHolomorphic (SmoothAlmostComplexStructure.pullback φ J)) :
    (u.mapDiffeomorph φ hφ).IsHolomorphic J := by
  intro z hz
  have hdu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z :=
    (u.smooth.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hz)
      ball_subset_closedBall)).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, ℂ) I' (φ ∘ u) z Complex.I =
    J (φ (u z)) (mfderiv 𝓘(ℝ, ℂ) I' (φ ∘ u) z (1 : ℂ))
  rw [mfderiv_comp z (φ.mdifferentiable (by simp) _) hdu]
  change mfderiv I I' φ (u z) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I) =
    J (φ (u z)) (mfderiv I I' φ (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
  rw [hu z hz]
  exact SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] [IsManifold I' ∞ N] in
/-- Target transport preserves actual nonconstancy on the closed source. -/
theorem Disc.nonconstant_mapDiffeomorph_iff (φ : M ≃ₘ⟮I, I'⟯ N)
    (hφ : MapsTo φ L K) (u : Disc I L) :
    (u.mapDiffeomorph φ hφ).Nonconstant ↔ u.Nonconstant := by
  constructor
  · rintro ⟨z, w, h⟩
    exact ⟨z, w, fun heq ↦ h (congrArg φ heq)⟩
  · rintro ⟨z, w, h⟩
    exact ⟨z, w, fun heq ↦ h (φ.injective heq)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The full within area density transports at closed boundary points as well. -/
theorem boundaryAreaDensity_comp_diffeomorph (φ : M ≃ₘ⟮I, I'⟯ N)
    (form : SmoothTwoForm I' N) {u : ℂ → M} {S : Set ℂ}
    (hS : UniqueDiffOn ℝ S) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u S)
    {z : ℂ} (hz : z ∈ S) :
    boundaryAreaDensity form (φ ∘ u) S z =
      boundaryAreaDensity (SmoothForm.mpullback φ φ.contMDiff form) u S z := by
  have hc := mfderivWithin_comp (u := univ) z
    (φ.mdifferentiable (by simp) _).mdifferentiableWithinAt
    (hu.mdifferentiableOn (by simp) z hz) (mapsTo_univ _ _)
    (hS.uniqueMDiffOn z hz)
  rw [mfderivWithin_univ] at hc
  have hd (v : ℂ) := DFunLike.congr_fun hc (show TangentSpace 𝓘(ℝ, ℂ) z from v)
  rw [boundaryAreaDensity, boundaryAreaDensity, SmoothForm.eval₂_mpullback,
    hd 1, hd Complex.I]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Disc area is functorial under a target diffeomorphism, with the actual pulled form. -/
theorem Disc.area_mapDiffeomorph (φ : M ≃ₘ⟮I, I'⟯ N) (hφ : MapsTo φ L K)
    (form : SmoothTwoForm I' N) (u : Disc I L) :
    (u.mapDiffeomorph φ hφ).area form =
      u.area (SmoothForm.mpullback φ φ.contMDiff form) := by
  have hS : UniqueDiffOn ℝ (closedDisc : Set ℂ) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
      exact nonempty_ball.2 zero_lt_one)
  apply setIntegral_congr_fun isClosed_closedBall.measurableSet
  intro z hz
  exact boundaryAreaDensity_comp_diffeomorph φ form hS u.smooth hz

/-- Transport a genuine holomorphic disc to the original target equation. -/
@[expose]
def HolomorphicDisc.mapDiffeomorph (φ : M ≃ₘ⟮I, I'⟯ N) (hφ : MapsTo φ L K)
    {J : SmoothAlmostComplexStructure I' N}
    (u : HolomorphicDisc I L (SmoothAlmostComplexStructure.pullback φ J)) :
    HolomorphicDisc I' K J :=
  ⟨u.val.mapDiffeomorph φ hφ, Disc.isHolomorphic_mapDiffeomorph φ hφ u.property⟩

end DiscTransport

section SphereTransport

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  [MetricSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- A target diffeomorphism transports the actual smooth sphere, including infinity. -/
@[expose]
def HolomorphicSphere.mapDiffeomorph (φ : M ≃ₘ⟮I, I'⟯ N)
    {J : SmoothAlmostComplexStructure I' N}
    (u : HolomorphicSphere (SmoothAlmostComplexStructure.pullback φ J)) :
    HolomorphicSphere J := by
  refine ⟨φ ∘ u.val, φ.contMDiff.comp u.property.1, ?_⟩
  intro z
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℂ → OnePoint ℂ) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (∞ : ℕ∞ω) ≤ ω from le_top)
  have hdu : MDifferentiableAt 𝓘(ℝ, ℂ) I
      (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) z :=
    ((u.property.1.comp hc) z).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, ℂ) I' (φ ∘ (fun w : ℂ ↦ u.val (w : OnePoint ℂ))) z Complex.I =
    J (φ (u.val (z : OnePoint ℂ)))
      (mfderiv 𝓘(ℝ, ℂ) I' (φ ∘ (fun w : ℂ ↦ u.val (w : OnePoint ℂ))) z (1 : ℂ))
  rw [mfderiv_comp z (φ.mdifferentiable (by simp) _) hdu]
  change mfderiv I I' φ (u.val (z : OnePoint ℂ))
      (mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) z Complex.I) =
    J (φ (u.val (z : OnePoint ℂ)))
      (mfderiv I I' φ (u.val (z : OnePoint ℂ))
        (mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) z (1 : ℂ)))
  rw [u.property.2 z]
  exact SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _ _

@[simp]
theorem HolomorphicSphere.mapDiffeomorph_apply (φ : M ≃ₘ⟮I, I'⟯ N)
    {J : SmoothAlmostComplexStructure I' N}
    (u : HolomorphicSphere (SmoothAlmostComplexStructure.pullback φ J)) (z : OnePoint ℂ) :
    (u.mapDiffeomorph φ).val z = φ (u.val z) := rfl

/-- Target transport preserves actual nonconstancy on the whole compact sphere. -/
theorem HolomorphicSphere.nonconstant_mapDiffeomorph_iff (φ : M ≃ₘ⟮I, I'⟯ N)
    {J : SmoothAlmostComplexStructure I' N}
    (u : HolomorphicSphere (SmoothAlmostComplexStructure.pullback φ J)) :
    (∃ x y, (u.mapDiffeomorph φ).val x ≠ (u.mapDiffeomorph φ).val y) ↔
      ∃ x y, u.val x ≠ u.val y := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, fun heq ↦ h (congrArg φ heq)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, fun heq ↦ h (φ.injective heq)⟩

/-- The actual affine sphere area transports with the pulled-back symplectic form. -/
theorem HolomorphicSphere.area_mapDiffeomorph (φ : M ≃ₘ⟮I, I'⟯ N)
    (form : SmoothTwoForm I' N) {J : SmoothAlmostComplexStructure I' N}
    (u : HolomorphicSphere (SmoothAlmostComplexStructure.pullback φ J)) :
    (u.mapDiffeomorph φ).area form =
      u.area (SmoothForm.mpullback φ φ.contMDiff form) := by
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℂ → OnePoint ℂ) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (∞ : ℕ∞ω) ≤ ω from le_top)
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ boundaryAreaDensity_comp_diffeomorph φ form
    uniqueDiffOn_univ (u.property.1.comp hc).contMDiffOn (mem_univ z)

end SphereTransport

namespace V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form) (hω : form.IsSymplectic)

/-- The actual smooth Hamiltonian time map, with its actual reverse as inverse. -/
@[expose]
def chordFlowDiffeomorph (s t : ℝ) : M ≃ₘ⟮I, I⟯ M :=
  { toFun := chordFlow P s t
    invFun := chordFlow P t s
    left_inv x := by rw [chordFlow_trans P hω.isNondegenerate, chordFlow_self]
    right_inv x := by rw [chordFlow_trans P hω.isNondegenerate, chordFlow_self]
    contMDiff_toFun := (chordFlow_contMDiff P hω.isNondegenerate).comp
      ((contMDiff_const (c := (s, t))).prodMk contMDiff_id)
    contMDiff_invFun := (chordFlow_contMDiff P hω.isNondegenerate).comp
      ((contMDiff_const (c := (t, s))).prodMk contMDiff_id) }

omit [I.Boundaryless] in
@[simp]
theorem chordFlowDiffeomorph_apply (s t : ℝ) (x : M) :
    chordFlowDiffeomorph P hω s t x = chordFlow P s t x := rfl

omit [I.Boundaryless] in
@[simp]
theorem chordFlowDiffeomorph_symm_apply (s t : ℝ) (x : M) :
    (chordFlowDiffeomorph P hω s t).symm x = chordFlow P t s x := rfl

/-- Every actual Hamiltonian time map preserves the original smooth symplectic form. -/
theorem chordFlowDiffeomorph_mpullback (s t : ℝ) :
    SmoothForm.mpullback (chordFlowDiffeomorph P hω s t)
      (chordFlowDiffeomorph P hω s t).contMDiff form = form := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback]
  exact chordFlow_mpullback P hω s t

/-- Freezing the straightened family is exactly pullback by the frozen actual time map. -/
theorem chordFlowStraightenedData_freezeSmooth (b : ℝ) :
    (chordFlowStraightenedData P hω).complexStructure.freezeSmooth b =
      SmoothAlmostComplexStructure.pullback (chordFlowDiffeomorph P hω 0 b)
        (P.complexStructure.freezeSmooth b) := by
  apply (SmoothAlmostComplexStructure.eq_pullback_iff _ _).2
  intro x v
  have hfreeze (Q : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤)
      (x : M) (v : TangentSpace I x) :
      Q.freezeSmooth b x v = Q.tangentEndomorphism (b, x) v := by
    change (Q.freezeSmooth b).toEndomorphism x v = _
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact Q.freeze_apply b x v
  change mfderiv I I (chordFlow P 0 b) x
      ((chordFlowStraightenedData P hω).complexStructure.freezeSmooth b x v) =
    (P.complexStructure.freezeSmooth b) (chordFlow P 0 b x)
      (mfderiv I I (chordFlow P 0 b) x v)
  rw [hfreeze, hfreeze]
  change mfderiv I I (chordFlow P 0 b) x
      (chordFlowPulledStructure P hω.isNondegenerate x b v) =
    P.complexStructure.tangentEndomorphism (b, chordFlow P 0 b x)
      (mfderiv I I (chordFlow P 0 b) x v)
  simp_rw [← chordFlowTangentTransport_apply P hω.isNondegenerate]
  exact (chordFlowTangentTransport P hω.isNondegenerate x b).apply_symm_apply _

/-- Transport a straightened frozen bubble back by its actual frozen time map. -/
@[expose]
def chordFlowBubbleDisc (b : ℝ) {L K : Set M}
    (hφ : MapsTo (chordFlowDiffeomorph P hω 0 b) L K)
    (u : HolomorphicDisc I L
      ((chordFlowStraightenedData P hω).complexStructure.freezeSmooth b)) :
    HolomorphicDisc I K (P.complexStructure.freezeSmooth b) := by
  refine ⟨u.val.mapDiffeomorph (chordFlowDiffeomorph P hω 0 b) hφ, ?_⟩
  apply Disc.isHolomorphic_mapDiffeomorph
  rw [← chordFlowStraightenedData_freezeSmooth P hω b]
  exact u.property

@[simp]
theorem chordFlowBubbleDisc_apply (b : ℝ) {L K : Set M}
    (hφ : MapsTo (chordFlowDiffeomorph P hω 0 b) L K)
    (u : HolomorphicDisc I L
      ((chordFlowStraightenedData P hω).complexStructure.freezeSmooth b)) (z : ℂ) :
    (chordFlowBubbleDisc P hω b hφ u).val z = chordFlow P 0 b (u.val z) := rfl

/-- Returning to the original Hamiltonian frame preserves the actual bubble area. -/
theorem chordFlowBubbleDisc_area (b : ℝ) {L K : Set M}
    (hφ : MapsTo (chordFlowDiffeomorph P hω 0 b) L K)
    (u : HolomorphicDisc I L
      ((chordFlowStraightenedData P hω).complexStructure.freezeSmooth b)) :
    (chordFlowBubbleDisc P hω b hφ u).val.area form = u.val.area form := by
  change (u.val.mapDiffeomorph (chordFlowDiffeomorph P hω 0 b) hφ).area form = _
  rw [Disc.area_mapDiffeomorph, chordFlowDiffeomorph_mpullback]

/-- Returning to the original frame preserves nonconstancy on the entire closed disc. -/
theorem chordFlowBubbleDisc_nonconstant_iff (b : ℝ) {L K : Set M}
    (hφ : MapsTo (chordFlowDiffeomorph P hω 0 b) L K)
    (u : HolomorphicDisc I L
      ((chordFlowStraightenedData P hω).complexStructure.freezeSmooth b)) :
    (chordFlowBubbleDisc P hω b hφ u).val.Nonconstant ↔ u.val.Nonconstant :=
  u.val.nonconstant_mapDiffeomorph_iff (chordFlowDiffeomorph P hω 0 b) hφ

/-- Transport a straightened frozen sphere back by its actual frozen time map. -/
@[expose]
def chordFlowBubbleSphere (b : ℝ)
    (u : HolomorphicSphere
      ((chordFlowStraightenedData P hω).complexStructure.freezeSmooth b)) :
    HolomorphicSphere (P.complexStructure.freezeSmooth b) :=
  HolomorphicSphere.mapDiffeomorph (chordFlowDiffeomorph P hω 0 b)
    ⟨u.val, u.property.1, by
      rw [← chordFlowStraightenedData_freezeSmooth P hω b]
      exact u.property.2⟩

@[simp]
theorem chordFlowBubbleSphere_apply (b : ℝ)
    (u : HolomorphicSphere
      ((chordFlowStraightenedData P hω).complexStructure.freezeSmooth b)) (z : OnePoint ℂ) :
    (chordFlowBubbleSphere P hω b u).val z = chordFlow P 0 b (u.val z) := rfl

/-- Returning to the original frame preserves the actual symplectic sphere area. -/
theorem chordFlowBubbleSphere_area (b : ℝ)
    (u : HolomorphicSphere
      ((chordFlowStraightenedData P hω).complexStructure.freezeSmooth b)) :
    (chordFlowBubbleSphere P hω b u).area form = u.area form := by
  rw [chordFlowBubbleSphere, HolomorphicSphere.area_mapDiffeomorph,
    chordFlowDiffeomorph_mpullback]
  rfl

/-- Returning to the original frame preserves nonconstancy, including infinity. -/
theorem chordFlowBubbleSphere_nonconstant_iff (b : ℝ)
    (u : HolomorphicSphere
      ((chordFlowStraightenedData P hω).complexStructure.freezeSmooth b)) :
    (∃ x y, (chordFlowBubbleSphere P hω b u).val x ≠
      (chordFlowBubbleSphere P hω b u).val y) ↔ ∃ x y, u.val x ≠ u.val y := by
  rw [chordFlowBubbleSphere, HolomorphicSphere.nonconstant_mapDiffeomorph_iff]

end V4

end JainFirst.Floer
