module

public import JainFirst.Floer.StripCore
public import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Chord generators for a globally split Hamiltonian

For the actual `HamiltonianChord` type, projection and pairing give inverse maps. The
Hamiltonian identity is required at every time and point. No almost complex structure
enters this generator calculation. Paired generators carry the sum of their parities.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.SplitProduct

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB) (P : StripData (formA.prod formB))

/-- A globally split Hamiltonian has the product Hamiltonian vector field. -/
theorem hamiltonianVectorField_split (hAform : formA.IsNondegenerate)
    (hBform : formB.IsNondegenerate)
    (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
    (t : ℝ) (p : M × N) :
    (formA.prod formB).hamiltonianVectorField (fun q ↦ P.hamiltonian (t, q)) p =
      (formA.hamiltonianVectorField (fun q ↦ A.hamiltonian (t, q)) p.1,
        formB.hamiltonianVectorField (fun q ↦ B.hamiltonian (t, q)) p.2) := by
  have hA : MDifferentiable I 𝓘(ℝ) (fun q ↦ A.hamiltonian (t, q)) :=
    (A.hamiltonian.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
      (by simp)
  have hB : MDifferentiable J 𝓘(ℝ) (fun q ↦ B.hamiltonian (t, q)) :=
    (B.hamiltonian.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
      (by simp)
  have hv := (hAform.isHamiltonianVectorField_hamiltonianVectorField
      (fun q ↦ A.hamiltonian (t, q))).prod
    (hBform.isHamiltonianVectorField_hamiltonianVectorField
      (fun q ↦ B.hamiltonian (t, q))) hA hB
  have he := (hAform.prod hBform).isHamiltonianVectorField_iff_eq.mp hv
  have hfun : (fun q ↦ P.hamiltonian (t, q)) =
      (fun q : M × N ↦ A.hamiltonian (t, q.1) + B.hamiltonian (t, q.2)) :=
    funext (hH t)
  rw [hfun, ← he]
  exact Prod.ext (Manifold.prodVectorField_fst _ _ p) (Manifold.prodVectorField_snd _ _ p)

variable {L₀ L₁ : Set M} {K₀ K₁ : Set N}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem chord_differentiable
    (x : HamiltonianChord P (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ) (I.prod J) (x.val ∘ chordParameter) t :=
  (x.property.2.2.1.mdifferentiableOn (by simp)).mdifferentiableAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Projection of a product chord to its first factor, for a globally split Hamiltonian. -/
def chordFst (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
    (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
    (x : HamiltonianChord P (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)) : HamiltonianChord A L₀ L₁ :=
  ⟨ContinuousMap.fst.comp x.val, x.property.1.1, x.property.2.1.1,
    contMDiff_fst.comp_contMDiffOn x.property.2.2.1, fun t ht ↦ by
      have hd := (chord_differentiable P x ht).mfderiv_fst_apply (1 : ℝ)
      rw [x.property.2.2.2 t ht, hamiltonianVectorField_split A B P hAform hBform hH] at hd
      exact hd⟩

/-- Projection of a product chord to its second factor. -/
def chordSnd (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
    (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
    (x : HamiltonianChord P (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)) : HamiltonianChord B K₀ K₁ :=
  ⟨ContinuousMap.snd.comp x.val, x.property.1.2, x.property.2.1.2,
    contMDiff_snd.comp_contMDiffOn x.property.2.2.1, fun t ht ↦ by
      have hd := (chord_differentiable P x ht).mfderiv_snd_apply (1 : ℝ)
      rw [x.property.2.2.2 t ht, hamiltonianVectorField_split A B P hAform hBform hH] at hd
      exact hd⟩

/-- Pairing two factor chords produces a product chord. -/
def chordPair (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
    (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
    (x : HamiltonianChord A L₀ L₁) (y : HamiltonianChord B K₀ K₁) :
    HamiltonianChord P (L₀ ×ˢ K₀) (L₁ ×ˢ K₁) := by
  refine ⟨x.val.prodMk y.val, ⟨x.property.1, y.property.1⟩,
    ⟨x.property.2.1, y.property.2.1⟩,
    x.property.2.2.1.prodMk y.property.2.2.1, fun t ht ↦ ?_⟩
  have hx := (x.property.2.2.1.mdifferentiableOn (by simp)).mdifferentiableAt
    (Icc_mem_nhds ht.1 ht.2)
  have hy := (y.property.2.2.1.mdifferentiableOn (by simp)).mdifferentiableAt
    (Icc_mem_nhds ht.1 ht.2)
  rw [hamiltonianVectorField_split A B P hAform hBform hH]
  change mfderiv 𝓘(ℝ) (I.prod J)
    (fun s ↦ ((x.val ∘ chordParameter) s, (y.val ∘ chordParameter) s)) t (1 : ℝ) = _
  rw [mfderiv_prodMk hx hy]
  exact Prod.ext (x.property.2.2.2 t ht) (y.property.2.2.2 t ht)

/-- The actual generator bijection for product Lagrangians and globally split Hamiltonians. -/
def chordEquiv (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
    (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2)) :
    HamiltonianChord P (L₀ ×ˢ K₀) (L₁ ×ˢ K₁) ≃
      HamiltonianChord A L₀ L₁ × HamiltonianChord B K₀ K₁ where
  toFun x := (chordFst A B P hAform hBform hH x, chordSnd A B P hAform hBform hH x)
  invFun xy := chordPair A B P hAform hBform hH xy.1 xy.2
  left_inv x := by apply Subtype.ext; rfl
  right_inv xy := by apply Prod.ext <;> apply Subtype.ext <;> rfl

/-- Paired parity on product generators is the sum of the factor parities. -/
def chordParity (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
    (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
    (a : HamiltonianChord A L₀ L₁ → ZMod 2) (b : HamiltonianChord B K₀ K₁ → ZMod 2)
    (x : HamiltonianChord P (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)) : ZMod 2 :=
  a ((chordEquiv A B P hAform hBform hH) x).1 + b ((chordEquiv A B P hAform hBform hH) x).2

/-- The generator bijection preserves the specified paired parity. -/
theorem chordPair_parity (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
    (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
    (a : HamiltonianChord A L₀ L₁ → ZMod 2) (b : HamiltonianChord B K₀ K₁ → ZMod 2)
    (x : HamiltonianChord A L₀ L₁) (y : HamiltonianChord B K₀ K₁) :
    chordParity A B P hAform hBform hH a b (chordPair A B P hAform hBform hH x y) = a x + b y := rfl

end JainFirst.Floer.SplitProduct
