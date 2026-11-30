module

public import JainFirst.FredholmPathCobordism
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional
public import Mathlib.Data.ZMod.Basic

/-!
# Mod-two counts at the ends of an evaluation cobordism

The boundary of a compact Hausdorff one-manifold is finite and even. Consequently its two
specified ends are finite and have the same cardinality modulo two. No orientation is used.
For a smooth time function the regular-band theorem constructs the required boundary
identification. For a transverse Fredholm path equation of index one, the integrated
Fredholm level-set theorem constructs that time function and its regular endpoints.

Compactness is an explicit hypothesis: these results do not construct a Gromov topology or
prove compactness of holomorphic-disc moduli.
-/

public noncomputable section

open Function Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst

/-- The two parts of the boundary of a compact Hausdorff one-manifold are finite and have
equal mod-two counts. The boundary identification is an equivalence, not a parity premise. -/
theorem finite_modTwo_card_eq_of_boundary_equiv {C A B : Type*}
    [TopologicalSpace C] [ChartedSpace (EuclideanHalfSpace 1) C]
    [CompactSpace C] [T2Space C] (e : ↥((𝓡∂ 1).boundary C) ≃ A ⊕ B) :
    Finite A ∧ Finite B ∧ (Nat.card A : ZMod 2) = (Nat.card B : ZMod 2) := by
  have hfinite := ModelWithCorners.finite_boundary_euclideanHalfSpace_one (M := C)
  let : Finite ↥((𝓡∂ 1).boundary C) := hfinite.to_subtype
  let : Finite (A ⊕ B) := Finite.of_equiv _ e
  let : Finite A := Finite.of_injective (Sum.inl : A → A ⊕ B) Sum.inl_injective
  let : Finite B := Finite.of_injective (Sum.inr : B → A ⊕ B) Sum.inr_injective
  refine ⟨inferInstance, inferInstance, ?_⟩
  have heven : Even (Nat.card A + Nat.card B) := by
    rw [← Nat.card_sum, ← Nat.card_congr e, Nat.card_coe_set_eq]
    exact ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one
  obtain ⟨m, hm⟩ := heven
  have hz : (Nat.card A : ZMod 2) + (Nat.card B : ZMod 2) = 0 := by
    have h := congrArg (fun n : ℕ ↦ (n : ZMod 2)) hm
    push_cast at h
    have hmzero : (m : ZMod 2) + (m : ZMod 2) = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    exact h.trans hmzero
  apply sub_eq_zero.mp
  simpa only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two] using hz

/-- A compact band of a smooth time function on a boundaryless one-manifold cobords its
two regular endpoint fibres. In particular the fibres are finite with equal mod-two counts. -/
theorem finite_modTwo_card_eq_of_compact_regular_band
    {V H C : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    [I.Boundaryless] [TopologicalSpace C] [ChartedSpace H C] [IsManifold I 1 C]
    [T2Space C] {t : C → ℝ} {a b : ℝ}
    (ht : ContMDiff I 𝓘(ℝ) 1 t) (hdim : finrank ℝ V = 1)
    (ha : IsRegularValue I 𝓘(ℝ) t a) (hb : IsRegularValue I 𝓘(ℝ) t b)
    (hab : a < b) (hcompact : IsCompact (t ⁻¹' Icc a b)) :
    Finite {x : C // t x = a} ∧ Finite {x : C // t x = b} ∧
      (Nat.card {x : C // t x = a} : ZMod 2) =
        (Nat.card {x : C // t x = b} : ZMod 2) := by
  have hd : finrank ℝ V = 0 + 1 := hdim
  let := scalarRegularBandChartedSpace ht hd ha hb hab
  let : CompactSpace (t ⁻¹' Icc a b) := isCompact_iff_compactSpace.1 hcompact
  exact finite_modTwo_card_eq_of_boundary_equiv
    (scalarRegularBandBoundaryHomeomorph ht hd ha hb hab).toEquiv

/-- A compact regular Fredholm level of index zero is finite. This supplies finiteness from
regularity and compactness, rather than imposing it as an independent count hypothesis. -/
theorem finite_regularFredholmLevelSet {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} {c : Y} {k : ℕ∞ω} (hk : 1 ≤ k) (hf : ContDiff ℝ k f)
    (hFred : ∀ x, f x = c → (fderiv ℝ f x).IsFredholm)
    (hsurj : ∀ x, f x = c → Surjective (fderiv ℝ f x))
    (hindex : ∀ x, f x = c → (fderiv ℝ f x).index = 0)
    (hcompact : IsCompact {x : X | f x = c}) : Finite {x : X // f x = c} := by
  let := regularFredholmLevelSetChartedSpace (d := 0) hk hf hFred hsurj
    (fun x hx ↦ by simpa using hindex x hx)
  let : CompactSpace {x : X // f x = c} := isCompact_iff_compactSpace.1 hcompact
  let : DiscreteTopology {x : X // f x = c} :=
    ChartedSpace.discreteTopology (Fin 0 → ℝ) _
  exact finite_of_compact_of_discrete

/-- A transverse Fredholm path equation of index one has finite endpoint solutions of
equal mod-two count if its solution band is compact and both endpoint equations are regular.
All analytic assumptions concern the displayed equation and its actual derivatives. -/
theorem finite_modTwo_card_eq_of_fredholm_path {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : X × ℝ → Y} {c : Y} {k : ℕ∞ω} (hk : 1 ≤ k) (hg : ContDiff ℝ k g)
    (hFred : ∀ z, g z = c → (fderiv ℝ g z).IsFredholm)
    (hsurj : ∀ z, g z = c → Surjective (fderiv ℝ g z))
    (hindex : ∀ z, g z = c → (fderiv ℝ g z).index = 1)
    (h₀ : IsRegularParameter g c 0) (h₁ : IsRegularParameter g c 1)
    (hcompact : IsCompact {z : X × ℝ | g z = c ∧ z.2 ∈ Icc (0 : ℝ) 1}) :
    Finite {x : X // g (x, 0) = c} ∧ Finite {x : X // g (x, 1) = c} ∧
      (Nat.card {x : X // g (x, 0) = c} : ZMod 2) =
        (Nat.card {x : X // g (x, 1) = c} : ZMod 2) := by
  obtain ⟨C₀, C₁, C, _, _, _, _, _, ⟨e⟩⟩ := pathLevelSet_cobordism (d := 0) hk hg
    hFred hsurj (fun z hz ↦ by simpa using hindex z hz) h₀ h₁
  let := C₀
  let := C₁
  let := C
  let band : Set {z : X × ℝ // g z = c} := {z : {z : X × ℝ // g z = c} | z.1.2 ∈ Icc (0 : ℝ) 1}
  have hc : IsCompact band := by
    apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).2
    have himage : Subtype.val '' band =
        {z : X × ℝ | g z = c ∧ z.2 ∈ Icc (0 : ℝ) 1} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.property, hw⟩
      · intro hz
        exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
    rw [himage]
    exact hcompact
  let : CompactSpace ((fun z : {z : X × ℝ // g z = c} ↦ z.1.2) ⁻¹' Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 hc
  exact finite_modTwo_card_eq_of_boundary_equiv e.toEquiv

end JainFirst
