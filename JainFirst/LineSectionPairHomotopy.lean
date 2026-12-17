module

public import JainFirst.DeterminantSectionHomotopy
import all JainFirst.RelativeLineWinding

/-!
# Comparing relative line sections over a common base map

Two actual maps into a Thom pair can be interpolated in each fibre when
their projections agree. Common determinant rays keep the interpolation
nonzero on the relative subspace, without a pullback bundle construction.
-/

public noncomputable section

open Bundle CategoryTheory Set TauCeti
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {P : TopPair.{0}} {B ι : Type} [TopologicalSpace B]
  (C : VectorBundleCore ℂ B ℂ ι) (g : C(P.fst, B))
  (f k : P ⟶ thomPair ℂ C.Fiber)
  (hpf : ∀ x, (TopPair.Hom.fst f x).proj = g x)
  (hpk : ∀ x, (TopPair.Hom.fst k x).proj = g x)

local instance : VectorBundle ℝ ℂ C.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ C.Fiber

/-- The fibre coordinate in the preferred complex chart of a line core. -/
@[expose]
def thomPairFibreCoordinate (x : P.fst) : ℂ := (TopPair.Hom.fst f x).2

/-- Linear interpolation between two actual Thom pair maps over the same
base map, when its boundary values stay nonzero. -/
def lineSectionPairHomotopy
    (hnz : ∀ (u : I) (x : P.snd),
      (1 - (u : ℝ)) • (thomPairFibreCoordinate C f (P.map x)) +
        (u : ℝ) • (thomPairFibreCoordinate C k (P.map x)) ≠ 0) :
    TopPair.Homotopy f k := by
  have hηf (x : P.fst) :
      (⟨g x, (thomPairFibreCoordinate C f x)⟩ : C.TotalSpace) = TopPair.Hom.fst f x :=
    congrArg (fun b : B ↦ (⟨b, (thomPairFibreCoordinate C f x)⟩ : C.TotalSpace)) (hpf x).symm
  have hηk (x : P.fst) :
      (⟨g x, (thomPairFibreCoordinate C k x)⟩ : C.TotalSpace) = TopPair.Hom.fst k x :=
    congrArg (fun b : B ↦ (⟨b, (thomPairFibreCoordinate C k x)⟩ : C.TotalSpace)) (hpk x).symm
  have hcf : Continuous fun x : P.fst ↦
      (⟨g x, (thomPairFibreCoordinate C f x)⟩ : C.TotalSpace) :=
    (TopPair.Hom.fst f).hom.continuous.congr fun x ↦ (hηf x).symm
  have hck : Continuous fun x : P.fst ↦
      (⟨g x, (thomPairFibreCoordinate C k x)⟩ : C.TotalSpace) :=
    (TopPair.Hom.fst k).hom.continuous.congr fun x ↦ (hηk x).symm
  let F (p : I × P.fst) : C.TotalSpace :=
    ⟨g p.2, (1 - (p.1 : ℝ)) • (thomPairFibreCoordinate C f p.2) +
      (p.1 : ℝ) • (thomPairFibreCoordinate C k p.2)⟩
  have hF : Continuous F := by
    have h : Continuous fun p : I × P.fst ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h).smul_totalSpace (hcf.comp continuous_snd)).add_totalSpace ℝ
      (h.smul_totalSpace (hck.comp continuous_snd))
  have hb (p : I × P.snd) : F (p.1, P.map p.2) ∈ zeroSectionCompl ℂ C.Fiber :=
    mem_zeroSectionCompl.mpr (hnz p.1 p.2)
  have h₀ (x : P.fst) : F (0, x) = TopPair.Hom.fst f x := by
    simpa only [F, show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_smul, zero_smul, add_zero] using hηf x
  have h₁ (x : P.fst) : F (1, x) = TopPair.Hom.fst k x := by
    simpa only [F, show ((1 : I) : ℝ) = 1 from rfl, sub_self, zero_smul, one_smul, zero_add] using hηk x
  exact {
    fst := ⟨⟨F, hF⟩, h₀, h₁⟩
    snd := ⟨⟨fun p ↦ ⟨F (p.1, P.map p.2), hb p⟩,
      (hF.comp (continuous_fst.prodMk (P.map.hom.continuous.comp continuous_snd))).subtype_mk _⟩,
      fun x ↦ Subtype.ext ((h₀ (P.map x)).trans (TopPair.Hom.w_apply _ x).symm),
      fun x ↦ Subtype.ext ((h₁ (P.map x)).trans (TopPair.Hom.w_apply _ x).symm)⟩ }

include hpf hpk in
/-- Actual pair maps with a common projection and boundary values in the
same convex zero-avoiding sets have equal relative winding pairings. -/
theorem complexLineSectionWinding_pair_eq_of_boundaryConvex
    (R : P.snd → Set ℂ) (hR : ∀ x, Convex ℝ (R x)) (hzero : ∀ x, (0 : ℂ) ∉ R x)
    (hfR : ∀ x, (thomPairFibreCoordinate C f (P.map x)) ∈ R x)
    (hkR : ∀ x, (thomPairFibreCoordinate C k (P.map x)) ∈ R x) :
    complexLineSectionWinding f = complexLineSectionWinding k := by
  have hnz (u : I) (x : P.snd) :
      (1 - (u : ℝ)) • (thomPairFibreCoordinate C f (P.map x)) +
        (u : ℝ) • (thomPairFibreCoordinate C k (P.map x)) ≠ 0 := by
    have hmem := hR x (hfR x) (hkR x) (sub_nonneg.mpr u.property.2) u.property.1
      (sub_add_cancel 1 (u : ℝ))
    intro heq
    rw [heq] at hmem
    exact hzero x hmem
  have H := lineSectionPairHomotopy C g f k hpf hpk hnz
  unfold complexLineSectionWinding
  rw [H.congr_singularHomologyMap Zₘ 2]

include hpf hpk in
/-- Boundary determinant rays determine winding even when the sections
are maps over a nonidentity base map. -/
theorem complexLineSectionWinding_pair_eq_of_determinantRays
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
    (L : P.snd → Submodule ℝ F) (hL : ∀ x, IsComplexRealForm (L x))
    (hfR : ∀ x, (thomPairFibreCoordinate C f (P.map x)) ∈ determinantSquareRay h₀ (hL x))
    (hkR : ∀ x, (thomPairFibreCoordinate C k (P.map x)) ∈ determinantSquareRay h₀ (hL x)) :
    complexLineSectionWinding f = complexLineSectionWinding k := by
  apply complexLineSectionWinding_pair_eq_of_boundaryConvex C g f k hpf hpk
    (fun x ↦ determinantSquareRay h₀ (hL x))
    (fun x ↦ determinantSquareRay_convex h₀ (hL x)) _ hfR hkR
  intro x hx
  exact ne_zero_of_mem_determinantSquareRay hx rfl

end JainFirst
