module

public import JainFirst.Unconditional.ProductModel.ChordModel
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps

/-!
# The small collar Hamiltonian: chords and caps (node `local-product-data`, step 1c)

Manuscript §4.2, proof of Lemma 4.3: *Choose the small Morse Hamiltonian with one constant chord
for each critical point and reference caps in a Weinstein neighbourhood.*

* `constCap`, `constCap_map`: the constant reference cap of a constant chord.
* `constChord`: for every strip datum with Hamiltonian `ε H₁`, the constant curve at the image of
  a critical point of `f` is a Hamiltonian chord (its vector field vanishes there,
  `hamiltonianVectorField_weinstein_eq` with `df_q = 0`).
* `exists_collarProfile_smallHamiltonian`: the generic form of step 1c for a compact Lagrangian
  embedding into the sphere product — collar, profile, and for every `κ > 0` an `ε` with the
  Hamiltonian clauses, the chord classification and the caps.
-/

@[expose] public noncomputable section

open Set Filter TauCeti Bundle
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ProductModel

open JainFirst.Floer JainFirst

set_option autoImplicit false

/-- **The constant reference cap** of a constant chord: the constant square. -/
def constCap {M : Type} [TopologicalSpace M] {L : Set M} (γ : C(ChordInterval, M))
    (h₀ : γ 0 ∈ L) (h₁ : γ 1 ∈ L) (hγ : ∀ t, γ t = γ 0) : SelfChordReferenceCap L γ h₀ h₁ where
  trace :=
    { toFun := fun _ ↦ ⟨γ 0, h₀⟩
      continuous_toFun := continuous_const
      source' := rfl
      target' := Subtype.ext (hγ 1).symm }
  homotopy :=
    { toFun := fun _ ↦ γ 0
      continuous_toFun := continuous_const
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun t ↦ (hγ t).symm
      prop' := fun _ _ _ ↦ rfl }

theorem constCap_map {M : Type} [TopologicalSpace M] {L : Set M} (γ : C(ChordInterval, M))
    (h₀ : γ 0 ∈ L) (h₁ : γ 1 ∈ L) (hγ : ∀ t, γ t = γ 0) (p : ChordInterval × ChordInterval) :
    (constCap γ h₀ h₁ hγ).map p = γ 0 := by
  unfold SelfChordReferenceCap.map
  rfl

variable {E : Type} [Fintype E]
  {F Hm P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Hm] {Im : ModelWithCorners ℝ F Hm} [Im.Boundaryless]
  [TopologicalSpace P] [ChartedSpace Hm P] [IsManifold Im ∞ P] {emb : P → Dart E → UnitSphere}
  {W : WeinsteinChart Im emb} {C : WeinsteinCollar W} {f : P → ℝ} {H₁ : (Dart E → UnitSphere) → ℝ}

/-- **Constant chords at critical points.** For every `ε` and every strip datum with
Hamiltonian `ε H₁`, the constant curve at the image of a critical point of `f` is a chord. -/
def constChord (hf : ContMDiff Im 𝓘(ℝ) ∞ f) (hH : IsCollarProfile C f H₁)
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (A : StripData (sphereProductForm (Dart E)))
    (hA : ∀ t x, A.hamiltonian (t, x) = ε * H₁ x) (q : P)
    (hq : modelDifferential (Im := Im) f q = 0) :
    HamiltonianChord A (range emb) (range emb) :=
  ⟨ContinuousMap.const _ (emb q), ⟨q, rfl⟩, ⟨q, rfl⟩, contMDiffOn_const, fun t _ ↦ by
    have hz : (⟨q, 0⟩ : CotangentBundle Im P) ∈ C.inner := C.zero_mem q
    have hX := hamiltonianVectorField_weinstein_eq hf hH hdim hz
    have h0 : verticalVector (⟨q, 0⟩ : CotangentBundle Im P)
        (-modelDifferential (Im := Im) f q) = 0 := by
      change ((0 : F), -modelDifferential (Im := Im) f q) = 0
      rw [hq, neg_zero]
      rfl
    have hfun : (fun y ↦ A.hamiltonian (t, y)) = (ε • H₁) := funext (hA t)
    rw [hfun, SmoothTwoForm.hamiltonianVectorField_const_smul]
    change mfderiv 𝓘(ℝ) (sphereProductModel (Dart E)) (fun _ ↦ emb q) t 1 =
      ε • (sphereProductForm (Dart E)).hamiltonianVectorField H₁ (emb q)
    rw [mfderiv_const, ← W.zero_section q]
    change (0 : TangentSpace 𝓘(ℝ) t →L[ℝ] _) 1 = _
    rw [hX]
    erw [h0, map_zero, smul_zero]
    rfl⟩

@[simp]
theorem constChord_apply (hf : ContMDiff Im 𝓘(ℝ) ∞ f) (hH : IsCollarProfile C f H₁)
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (A : StripData (sphereProductForm (Dart E)))
    (hA : ∀ t x, A.hamiltonian (t, x) = ε * H₁ x) (q : P)
    (hq : modelDifferential (Im := Im) f q = 0) (t : ChordInterval) :
    (constChord hf hH hdim ε A hA q hq).val t = emb q :=
  rfl

/-- **The small collar Hamiltonian of a compact Lagrangian brane** (generic form of step 1c).
For a Weinstein chart `W` of a compact Lagrangian embedding `emb` with brane `L = range emb` and a
smooth function `f`, there are a collar `C` and a collar profile `H₁` of `f`, fixed once, such
that for every `κ > 0` some `ε > 0` works for every strip datum `A` with Hamiltonian `ε H₁`: the
Hamiltonian clauses `SmallProfileHamiltonian A H₁ ε κ` hold, the chords from `L` to itself are
exactly the constant chords at the images of the critical points of `f`, and each has a constant
reference cap inside `W (C.inner)`. -/
theorem exists_collarProfile_smallHamiltonian [CompactSpace P] [T2Space P] [Nonempty P]
    (h : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding Im emb)
    (W : WeinsteinChart Im emb) (hf : ContMDiff Im 𝓘(ℝ) ∞ f)
    {L : Set (Dart E → UnitSphere)} (hL : L = range emb) :
    ∃ (C : WeinsteinCollar W) (H₁ : (Dart E → UnitSphere) → ℝ), IsCollarProfile C f H₁ ∧
      ∀ κ > 0, ∃ ε : ℝ, 0 < ε ∧ ∀ A : StripData (sphereProductForm (Dart E)),
        (∀ t x, A.hamiltonian (t, x) = ε * H₁ x) →
        SmallProfileHamiltonian A H₁ ε κ ∧
        (∀ g : HamiltonianChord A L L,
          ∃ q, modelDifferential (Im := Im) f q = 0 ∧ ∀ t, g.val t = emb q) ∧
        (∀ q, modelDifferential (Im := Im) f q = 0 →
          ∃ g : HamiltonianChord A L L, ∀ t, g.val t = emb q) ∧
        ∀ g : HamiltonianChord A L L,
          ∃ c : SelfChordReferenceCap L g.val g.property.1 g.property.2.1,
            ∀ p, c.map p ∈ W.map '' C.inner := by
  subst hL
  have hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) :=
    h.isLagrangianMap.two_mul_finrank
      (h.isImmersion.mfderiv_injective (by simp) (Classical.arbitrary P))
  obtain ⟨C⟩ := W.nonempty_collar
  obtain ⟨H₁, hH⟩ := W.exists_isCollarProfile hdim C hf
  obtain ⟨B, hB0, hB⟩ := exists_bound_hamiltonianVectorField hH.1
  obtain ⟨ε₀, hε₀, hchord⟩ := exists_chord_eq_const (C := C) hf hH hdim
  refine ⟨C, H₁, hH, fun κ hκ ↦ ?_⟩
  have hB1 : 0 < 2 * B + 1 := by linarith
  set ε := min ε₀ (κ / (2 * B + 1)) with hε_def
  have hε : 0 < ε := lt_min hε₀ (div_pos hκ hB1)
  have hεκ : ε * (2 * B + 1) ≤ κ :=
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hB1.le).trans_eq (div_mul_cancel₀ κ hB1.ne'))
  refine ⟨ε, hε, fun A hA ↦ ⟨smallProfileHamiltonian_of_bound hB0 hB hε hεκ A hA,
    hchord ε hε (min_le_left _ _) A hA, fun q hq ↦ ⟨constChord hf hH hdim ε A hA q hq,
      fun _ ↦ rfl⟩, fun g ↦ ?_⟩⟩
  obtain ⟨q, -, hg⟩ := hchord ε hε (min_le_left _ _) A hA g
  refine ⟨constCap g.val _ _ (fun t ↦ (hg t).trans (hg 0).symm), fun p ↦ ⟨⟨q, 0⟩, C.zero_mem q, ?_⟩⟩
  rw [constCap_map, hg 0, W.zero_section]

end JainFirst.Unconditional.ProductModel
