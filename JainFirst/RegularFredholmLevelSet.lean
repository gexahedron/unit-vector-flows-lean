module

public import JainFirst.ParametricTransversality
public import TauCeti.Analysis.Fredholm.LevelSet.Inclusion
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Regular Fredholm level sets

A regular Fredholm equation has a preferred manifold structure of the dimension given by its
index. The preferred charts are the implicit-function charts of Tau Ceti. A regular parameter
gives such a level set, and a solution at a regular parameter forces the index to be nonnegative.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

section LevelSet

variable {f : X → Y} {c : Y} {d : ℕ} {k : ℕ∞ω}
  (hk : 1 ≤ k) (hf : ContDiff ℝ k f)
  (hFred : ∀ x, f x = c → (fderiv ℝ f x).IsFredholm)
  (hsurj : ∀ x, f x = c → Surjective (fderiv ℝ f x))
  (hindex : ∀ x, f x = c → (fderiv ℝ f x).index = d)

omit [CompleteSpace X] [CompleteSpace Y] in
include hk hf in
private theorem strict_at_level :
    ∀ x ∈ {x | f x = c}, HasStrictFDerivAt f (fderiv ℝ f x) x :=
  fun _ _ ↦ (hf.of_le hk).contDiffAt.hasStrictFDerivAt_fderiv (by simp)

/-- The preferred atlas of a regular Fredholm level set of index `d`. -/
@[instance_reducible]
def regularFredholmLevelSetChartedSpace : ChartedSpace (Fin d → ℝ) {x // f x = c} :=
  levelSetChartedSpace (strict_at_level hk hf) hFred hsurj hindex

/-- With its preferred atlas a regular Fredholm level set of index `d` is a `C^k` manifold
modelled on `Fin d → ℝ`. -/
theorem isManifold_regularFredholmLevelSet :
    letI := regularFredholmLevelSetChartedSpace hk hf hFred hsurj hindex
    IsManifold (𝓘(ℝ, Fin d → ℝ)) k {x // f x = c} :=
  isManifold_levelSet (strict_at_level hk hf) hFred hsurj hindex fun _ _ ↦ hf.contDiffAt

/-- The inclusion of a regular Fredholm level set into its ambient Banach space is `C^k`. -/
theorem contMDiff_regularFredholmLevelSet_inclusion :
    letI := regularFredholmLevelSetChartedSpace hk hf hFred hsurj hindex
    ContMDiff (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, X)) k (Subtype.val : {x // f x = c} → X) :=
  contMDiff_coe_levelSet (strict_at_level hk hf) hFred hsurj hindex fun _ _ ↦ hf.contDiffAt

/-- The ambient image of the tangent space of a regular Fredholm level is the derivative's
kernel. -/
theorem range_mfderiv_regularFredholmLevelSet_inclusion (z : {x // f x = c}) :
    letI := regularFredholmLevelSetChartedSpace hk hf hFred hsurj hindex
    (mfderiv (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, X)) (Subtype.val : {x // f x = c} → X) z).range =
      (fderiv ℝ f z.1).ker :=
  range_mfderiv_coe_levelSet (strict_at_level hk hf) hFred hsurj hindex z

/-- A smooth ambient map with values in a regular Fredholm level set is smooth into the
preferred atlas on that level set. -/
theorem contMDiff_codRestrict_regularFredholmLevelSet {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {r : ℕ∞ω} {g : M → X}
    (hg : ContMDiff I (𝓘(ℝ, X)) r g) (hgc : ∀ z, f (g z) = c) :
    letI := regularFredholmLevelSetChartedSpace hk hf hFred hsurj hindex
    ContMDiff I (𝓘(ℝ, Fin d → ℝ)) r (fun z ↦ (⟨g z, hgc z⟩ : {x // f x = c})) :=
  hg.codRestrict_levelSet (strict_at_level hk hf) hFred hsurj hindex hgc

end LevelSet

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A regular parameter gives a `C^k` level set with smooth inclusion, of dimension equal to
the partial Fredholm index when the level is nonempty. A negative index forces the level set
to be empty. -/
theorem regularParameter_levelSet {f : X × P → Y} {c : Y} {p : P} {i : ℤ} {k : ℕ∞ω}
    (hk : 1 ≤ k) (hf : ContDiff ℝ k f) (hp : IsRegularParameter f c p)
    (hFred : ∀ x, f (x, p) = c →
      ((fderiv ℝ f (x, p)).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm ∧
        ((fderiv ℝ f (x, p)).comp (ContinuousLinearMap.inl ℝ X P)).index = i) :
    (∃ charts : ChartedSpace (Fin i.toNat → ℝ) {x // f (x, p) = c}, letI := charts
      IsManifold (𝓘(ℝ, Fin i.toNat → ℝ)) k {x // f (x, p) = c} ∧
        ContMDiff (𝓘(ℝ, Fin i.toNat → ℝ)) (𝓘(ℝ, X)) k
          (Subtype.val : {x // f (x, p) = c} → X)) ∧
    (i < 0 → IsEmpty {x // f (x, p) = c}) := by
  let g : X → Y := fun x ↦ f (x, p)
  have hg : ContDiff ℝ k g := hf.comp (contDiff_id.prodMk contDiff_const)
  have hderiv x :
      fderiv ℝ g x = (fderiv ℝ f (x, p)).comp (ContinuousLinearMap.inl ℝ X P) :=
    fderiv_fixedParameter ((hf.of_le hk).differentiable (by simp) (x, p))
  have hFred' x (hx : g x = c) : (fderiv ℝ g x).IsFredholm := by
    rw [hderiv x]
    exact (hFred x hx).1
  have hsurj' x (hx : g x = c) : Surjective (fderiv ℝ g x) := by
    rw [hderiv x]
    exact isRegularParameter_iff.1 hp x hx
  have hindex x (hx : g x = c) : (fderiv ℝ g x).index = i := by
    rw [hderiv x]
    exact (hFred x hx).2
  have hi x (hx : g x = c) : 0 ≤ i := by
    rw [← hindex x hx, (fderiv ℝ g x).index_of_surjective (hsurj' x hx)]
    exact Int.natCast_nonneg _
  have hd x (hx : g x = c) : (fderiv ℝ g x).index = (i.toNat : ℤ) := by
    rw [hindex x hx, Int.toNat_of_nonneg (hi x hx)]
  exact ⟨⟨regularFredholmLevelSetChartedSpace hk hg hFred' hsurj' hd,
    isManifold_regularFredholmLevelSet hk hg hFred' hsurj' hd,
    contMDiff_regularFredholmLevelSet_inclusion hk hg hFred' hsurj' hd⟩,
    fun hn ↦ ⟨fun z ↦ (not_lt_of_ge (hi z.1 z.2)) hn⟩⟩

end JainFirst
