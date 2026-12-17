module

public import JainFirst.RelativeLineWindingNaturality
public import JainFirst.LineSectionPairHomotopy
public import JainFirst.DeterminantSquareDisk
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all JainFirst.DeterminantSquareSection

/-!
# Comparing determinant windings along maps of bases

Tools for splitting the full cobordism determinant winding over a product.

* `continuous_lineCoreMap`: if the preferred transition functions of two complex line cores agree along a base
  map `g`, then `v ↦ c·v` (in the preferred charts) is a continuous bundle map over `g`.
* `lineCoreAlong_coordDetCore`: for squared determinant lines of pulled-back complex tangent atlases, agreement of
  the squared determinants of the tangent coordinate changes is enough.
* `complexLineSectionWinding_eq_of_lineCoreAlong`: a map of pairs into the Thom pair of the big line, over `g`,
  whose boundary values lie in the determinant rays `c·ray(R', L')` of a section of the small line, has the winding
  of that section.
* `complexLineSectionWinding_eq_of_rays`: the winding of a determinant section does not depend on the reference
  real form nor on the section within the rays.
* `range_mfderiv_comp_eq_of_range_eq`: the tangent image of an embedded submanifold, read in any smooth coordinates,
  does not depend on the parametrization.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-! ### Bundle maps between complex line cores -/

section LineCore

variable {B B' ι ι' : Type} [TopologicalSpace B] [TopologicalSpace B']
  (Z : VectorBundleCore ℂ B ℂ ι) (Z' : VectorBundleCore ℂ B' ℂ ι') (g : C(B', B))

/-- The preferred transition functions of `Z` along `g` agree locally with those of `Z'`. -/
def LineCoreAlong : Prop :=
  ∀ b₀ : B', ∀ᶠ b in 𝓝 b₀,
    Z.coordChange (Z.indexAt (g b)) (Z.indexAt (g b₀)) (g b) =
      Z'.coordChange (Z'.indexAt b) (Z'.indexAt b₀) b

variable {Z Z' g}

/-- Multiplication by a constant in the preferred charts is a continuous bundle map over `g`. -/
theorem continuous_lineCoreMap (h : LineCoreAlong Z Z' g) (c : ℂ) :
    Continuous fun v : Z'.TotalSpace ↦ (⟨g v.proj, c * (show ℂ from v.2)⟩ : Z.TotalSpace) := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ ?_
  have hp : ContinuousAt (fun v : Z'.TotalSpace ↦ v.proj) v₀ := Z'.continuous_proj.continuousAt
  refine (FiberBundle.continuousAt_totalSpace ℂ _).2 ⟨g.continuous.continuousAt.comp hp, ?_⟩
  have hz := ((FiberBundle.continuousAt_totalSpace ℂ
    (fun v : Z'.TotalSpace ↦ v) (x₀ := v₀)).1 continuousAt_id).2
  have hc := (continuousAt_const (y := c)).mul hz
  apply hc.congr_of_eventuallyEq
  filter_upwards [hp (h v₀.proj)] with v hv
  change Z.coordChange (Z.indexAt (g v.proj)) (Z.indexAt (g v₀.proj)) (g v.proj) (c * (show ℂ from v.2)) =
    c * Z'.coordChange (Z'.indexAt v.proj) (Z'.indexAt v₀.proj) v.proj v.2
  rw [hv]
  exact (Z'.coordChange (Z'.indexAt v.proj) (Z'.indexAt v₀.proj) v.proj).map_smul c v.2

/-- The fibre map `v ↦ c·v`, as a complex-linear equivalence of line fibres. -/
def lineCoreFibreEquiv (c : ℂ) (hc : c ≠ 0) (b : B') : Z'.Fiber b ≃L[ℂ] Z.Fiber (g b) :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ) (Units.mk0 c hc)

theorem lineCoreFibreEquiv_apply (c : ℂ) (hc : c ≠ 0) (b : B') (z : Z'.Fiber b) :
    (lineCoreFibreEquiv (Z := Z) (Z' := Z') (g := g) c hc b z : ℂ) =
      @HMul.hMul ℂ ℂ ℂ instHMul c z := rfl

/-- The induced map of Thom pairs. -/
def lineCoreThomPairMap (h : LineCoreAlong Z Z' g) (c : ℂ) (hc : c ≠ 0) :
    thomPair ℂ Z'.Fiber ⟶ thomPair ℂ Z.Fiber :=
  complexLineThomPairMap g (lineCoreFibreEquiv (Z := Z) (Z' := Z') (g := g) c hc)
    (continuous_lineCoreMap h c)

theorem lineCoreThomPairMap_fst_apply (h : LineCoreAlong Z Z' g) (c : ℂ) (hc : c ≠ 0)
    (v : Z'.TotalSpace) :
    TopPair.Hom.fst (lineCoreThomPairMap h c hc) v = ⟨g v.proj, c * (show ℂ from v.2)⟩ :=
  complexLineThomPairMap_fst_apply _ _ _ v

/-- **Comparison of windings along a base map.** Let `f` be a map of pairs into the Thom pair of the big line,
over `g`, and `s` a section of the small line. If on the subspace the values of `f` lie in the determinant ray of
`L x` with respect to `R₀`, those of `s` in the ray of `L' x` with respect to `R₀'`, and the two Maslov phases
differ by the constant factor `c`, then `f` and `s` have the same winding. -/
theorem complexLineSectionWinding_eq_of_lineCoreAlong {P : TopPair.{0}}
    {Z : VectorBundleCore ℂ B ℂ ι} {Z' : VectorBundleCore ℂ P.fst ℂ ι'} {g : C(P.fst, B)}
    (h : LineCoreAlong Z Z' g)
    (f : P ⟶ thomPair ℂ Z.Fiber) (hf : ∀ x, (TopPair.Hom.fst f x).proj = g x)
    (s : P ⟶ thomPair ℂ Z'.Fiber) (hs : ∀ x, (TopPair.Hom.fst s x).proj = x)
    {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    {R₀ : Submodule ℝ F} (h₀ : IsComplexRealForm R₀) {R₀' : Submodule ℝ F'} (h₀' : IsComplexRealForm R₀')
    (L : P.snd → Submodule ℝ F) (hL : ∀ x, IsComplexRealForm (L x))
    (L' : P.snd → Submodule ℝ F') (hL' : ∀ x, IsComplexRealForm (L' x))
    (c : ℂ) (hc : c ≠ 0) (hphase : ∀ x, c * h₀'.maslovPhase (hL' x) = h₀.maslovPhase (hL x))
    (hfR : ∀ x, (TopPair.Hom.fst f (P.map x)).2 ∈ determinantSquareRay h₀ (hL x))
    (hsR : ∀ x, (TopPair.Hom.fst s (P.map x)).2 ∈ determinantSquareRay h₀' (hL' x)) :
    complexLineSectionWinding f = complexLineSectionWinding s := by
  let k := s ≫ lineCoreThomPairMap h c hc
  have hk (x : P.fst) : TopPair.Hom.fst k x = ⟨g x, c * (show ℂ from (TopPair.Hom.fst s x).2)⟩ := by
    change TopPair.Hom.fst (lineCoreThomPairMap h c hc) (TopPair.Hom.fst s x) = _
    rw [lineCoreThomPairMap_fst_apply, hs]
  have hpk (x : P.fst) : (TopPair.Hom.fst k x).proj = g x := by rw [hk]
  have hkR (x : P.snd) : (TopPair.Hom.fst k (P.map x)).2 ∈ determinantSquareRay h₀ (hL x) := by
    rw [hk]
    have hsx := hsR x
    rw [determinantSquareRay, Set.mem_image] at hsx ⊢
    obtain ⟨r, hr, hrx⟩ := hsx
    refine ⟨r, hr, ?_⟩
    change (r : ℂ) * h₀.maslovPhase (hL x) = c * (show ℂ from (TopPair.Hom.fst s (P.map x)).2)
    rw [← hrx, ← hphase x]
    change (r : ℂ) * (c * h₀'.maslovPhase (hL' x)) = c * ((r : ℂ) * h₀'.maslovPhase (hL' x))
    ring
  have h₁ : complexLineSectionWinding f = complexLineSectionWinding k :=
    complexLineSectionWinding_pair_eq_of_determinantRays Z g f k hf hpk h₀ L hL hfR hkR
  rw [h₁]
  exact complexLineSectionWinding_naturality g _ _ s

end LineCore

/-! ### Independence of the reference and of the section -/

section Rays

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The phase of a real form relative to a second reference differs by a constant. -/
theorem maslovPhase_change_reference {R₀ R₀' L : Submodule ℝ F} (h₀ : IsComplexRealForm R₀)
    (h₀' : IsComplexRealForm R₀') (hL : IsComplexRealForm L) :
    h₀.maslovPhase h₀' * h₀'.maslovPhase hL = h₀.maslovPhase hL :=
  h₀.maslovPhase_mul_maslovPhase h₀' hL

variable {P : TopPair.{0}} {ι : Type} {Z : VectorBundleCore ℂ P.fst ℂ ι}

/-- The trivial line-core agreement along the identity. -/
theorem lineCoreAlong_refl : LineCoreAlong Z Z (ContinuousMap.id P.fst) :=
  fun _ ↦ Eventually.of_forall fun _ ↦ rfl

/-- **The winding of a determinant section is independent of the reference real form and of the section
within the rays.** -/
theorem complexLineSectionWinding_eq_of_rays (f s : P ⟶ thomPair ℂ Z.Fiber)
    (hf : ∀ x, (TopPair.Hom.fst f x).proj = x) (hs : ∀ x, (TopPair.Hom.fst s x).proj = x)
    {R₀ R₀' : Submodule ℝ F} (h₀ : IsComplexRealForm R₀) (h₀' : IsComplexRealForm R₀')
    (L : P.snd → Submodule ℝ F) (hL : ∀ x, IsComplexRealForm (L x))
    (hfR : ∀ x, (TopPair.Hom.fst f (P.map x)).2 ∈ determinantSquareRay h₀ (hL x))
    (hsR : ∀ x, (TopPair.Hom.fst s (P.map x)).2 ∈ determinantSquareRay h₀' (hL x)) :
    complexLineSectionWinding f = complexLineSectionWinding s :=
  complexLineSectionWinding_eq_of_lineCoreAlong lineCoreAlong_refl f hf s hs h₀ h₀' L hL L hL
    (h₀.maslovPhase h₀') (IsMaximalTotallyReal.maslovPhase_ne_zero _ _)
    (fun x ↦ maslovPhase_change_reference h₀ h₀' (hL x)) hfR hsR

end Rays

/-! ### Squared determinant lines of pulled-back complex tangent atlases -/

section TangentCores

variable {X X' F F' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
  [TopologicalSpace Y] [ChartedSpace F Y] [TopologicalSpace Y'] [ChartedSpace F' Y']
  [IsManifold 𝓘(ℂ, F) 1 Y] [IsManifold 𝓘(ℂ, F') 1 Y']

/-- The squared determinant line of the complex tangent atlas of `Y`, pulled back along coordinates `e`. -/
abbrev coordDetCore (e : C(X, Y)) :=
  squaredDeterminantCore (pullbackBundleCore (tangentBundleCore 𝓘(ℂ, F) Y) e)

/-- For squared determinant lines it is enough that the squared determinants of the tangent coordinate changes
agree along the base map. -/
theorem lineCoreAlong_coordDetCore (e : C(X, Y)) (e' : C(X', Y')) (g : C(X', X))
    (h : ∀ b₀ : X', ∀ᶠ b in 𝓝 b₀,
      (tangentCoordChange 𝓘(ℂ, F) (e (g b)) (e (g b₀)) (e (g b))).det ^ 2 =
        (tangentCoordChange 𝓘(ℂ, F') (e' b) (e' b₀) (e' b)).det ^ 2) :
    LineCoreAlong (coordDetCore (F := F) e) (coordDetCore (F := F') e') g := by
  intro b₀
  filter_upwards [h b₀] with b hb
  change (tangentCoordChange 𝓘(ℂ, F) (e (g b)) (e (g b₀)) (e (g b))).det ^ 2 •
      ContinuousLinearMap.id ℂ ℂ =
    (tangentCoordChange 𝓘(ℂ, F') (e' b) (e' b₀) (e' b)).det ^ 2 • ContinuousLinearMap.id ℂ ℂ
  rw [hb]

end TangentCores

/-! ### Tangent images do not depend on the parametrization -/

section TangentImage

variable {E₁ H₁ N₁ E₂ H₂ N₂ EM HM M F Y : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] [ChartedSpace F Y]

/-- If the image of one smooth embedding is contained in that of another, its tangent images, read in any smooth
coordinates, are contained in those of the other. -/
theorem range_mfderiv_comp_le_of_range_subset {j₁ : N₁ → M} {j₂ : N₂ → M}
    (h₁ : IsSmoothEmbedding I₁ IM ∞ j₁) (h₂ : IsSmoothEmbedding I₂ IM ∞ j₂)
    (hsub : range j₂ ⊆ range j₁) {e : M → Y} (he : ContMDiff IM 𝓘(ℝ, F) ∞ e)
    {x₁ : N₁} {x₂ : N₂} (hx : j₁ x₁ = j₂ x₂) :
    (mfderiv I₂ 𝓘(ℝ, F) (e ∘ j₂) x₂).range ≤ (mfderiv I₁ 𝓘(ℝ, F) (e ∘ j₁) x₁).range := by
  choose k hk using fun y : N₂ ↦ hsub (mem_range_self y)
  have hjk : j₁ ∘ k = j₂ := funext hk
  have hksm : ContMDiff I₂ I₁ ∞ k := h₁.contMDiff_iff_comp.mpr (hjk ▸ h₂.contMDiff)
  have hkx : k x₂ = x₁ := h₁.isEmbedding.injective ((hk x₂).trans hx.symm)
  have hcomp : e ∘ j₂ = (e ∘ j₁) ∘ k := by rw [← hjk]; rfl
  have hd₁ : MDifferentiableAt I₁ 𝓘(ℝ, F) (e ∘ j₁) (k x₂) :=
    (he.comp h₁.contMDiff).mdifferentiableAt (by simp)
  have hdk : MDifferentiableAt I₂ I₁ k x₂ := hksm.mdifferentiableAt (by simp)
  rw [hcomp, mfderiv_comp x₂ hd₁ hdk, hkx]
  rintro _ ⟨v, rfl⟩
  exact ⟨_, rfl⟩

/-- **Independence of the parametrization**: two smooth embeddings with the same image have the same tangent
images at corresponding points, read in any smooth coordinates. -/
theorem range_mfderiv_comp_eq_of_range_eq {j₁ : N₁ → M} {j₂ : N₂ → M}
    (h₁ : IsSmoothEmbedding I₁ IM ∞ j₁) (h₂ : IsSmoothEmbedding I₂ IM ∞ j₂)
    (hrange : range j₁ = range j₂) {e : M → Y} (he : ContMDiff IM 𝓘(ℝ, F) ∞ e)
    {x₁ : N₁} {x₂ : N₂} (hx : j₁ x₁ = j₂ x₂) :
    (mfderiv I₁ 𝓘(ℝ, F) (e ∘ j₁) x₁).range = (mfderiv I₂ 𝓘(ℝ, F) (e ∘ j₂) x₂).range :=
  le_antisymm (range_mfderiv_comp_le_of_range_subset h₂ h₁ hrange.le he hx.symm)
    (range_mfderiv_comp_le_of_range_subset h₁ h₂ hrange.ge he hx)

end TangentImage

end JainFirst.Unconditional.CrossBlock
