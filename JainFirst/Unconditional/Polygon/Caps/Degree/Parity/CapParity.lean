module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.StripParity
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.BasePath
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.BaseModel
public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.TransportExports
import all JainFirst.Unconditional.Polygon.Caps.Degree.Interface
import all JainFirst.Native.StripAnalysis.StripBoundarySignParity

/-!
# The parity of a cap index (node `cap-degree`, package C, C5/C6, CD-4)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, proof of Lemma 11.11 (with the linear gluing
formula (11.9) in the form `GZIdentity` of package B, and the transports of package A):

* **C5 (base doubling)** `inCap_basePathIn_index`: the input cap of the base path `J Λ → Λ` has index `0`. Two
  copies of it (the output copy is the same cap by `TransportOut` and the fibre conjugation by `J`, `TransportFibre`)
  glue along the constant base strip to the closed disc of a loop of Maslov index `-rk` (`gzLoop_maslovIndex_base`),
  so `2 · ind = rk - rk = 0`.
* **CD-4b (two caps)** `inCap_add_outCap_index`: an input cap and an output cap of one pair glued along the constant
  strip: `ind C_in + ind C_out = rk + μ`.
* **CD-4c (strip on a cap)** `inCap_index_eq_strip`: the index of an input cap of the pair `c = (Λ₀, Λ₁)` is the index
  of a strip `Z` from `c` to the base pair `(J Λ₁, Λ₁)`, plus the index of the base cap, plus the difference of two
  Maslov indices (two applications of `GZIdentity` with the same output cap).
* **C6 (generic cap parity)** `inCap_index_mod_two`: for a cap path `γ` carrying the orientation of a basis `e₀` of
  `Λ₀` to that of a basis `e₁` of `Λ₁`, `(ind C_in(γ) : ZMod 2) = pairDegree Ω e₀ e₁ + rk`, where `rk = dim Λ₀`; the
  term `rk` is the degree of the base pair `(J Λ, Λ)` for the orientations carried by the base path
  (`pairDegree_basePathIn`: the pairing matrix is `-[Ω(f_i, J f_j)]`, of sign `(-1)^rk`). This is the honest generic
  formula; the selected statements use that `rk = |Dart E|` is even. The output form `outCap_index_mod_two` follows by
  `TransportOut`.

Floer's strip parity (C4, `zOperator_index_mod_two`) and the Maslov parities of the glued loops (C1,
`gzLoop_maslovIndex_even_iff_of_orientations`) give the parity of the right-hand side of CD-4c.

A cap path between two Lagrangian planes that need not be transverse is produced by concatenation
(`capPathConcat`) through `J Λ₀`: `Λ₀ → J Λ₀ → J Λ₁`, each piece between transverse planes (`CapPath.nonempty`).
-/

public noncomputable section

open Complex Function Matrix Module Set TauCeti
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2.MarkedAffineSplice
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps JainFirst.DiscSobolev
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### Concatenation of cap paths -/

section Concat

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λm Λe : Submodule ℝ V}

/-- The frame of the concatenation: `γ₁` on `[-1, 0]` and then `γ₂` on `[0, 1]`, both reparametrized. -/
@[expose] def concatFrame (γ₁ : CapPath Ω J Λs Λm) (γ₂ : CapPath Ω J Λm Λe) (x : ℝ) : V →L[ℝ] V :=
  γ₂.frame (2 * x - 1) ∘L γ₁.frame (2 * x + 1)

omit [FiniteDimensional ℝ V] in
theorem concatFrame_of_nonpos (γ₁ : CapPath Ω J Λs Λm) (γ₂ : CapPath Ω J Λm Λe) {x : ℝ} (hx : x ≤ 0) :
    concatFrame γ₁ γ₂ x = γ₁.frame (2 * x + 1) := by
  rw [concatFrame, γ₂.left _ (by linarith), ContinuousLinearMap.id_comp]

omit [FiniteDimensional ℝ V] in
theorem concatFrame_of_nonneg (γ₁ : CapPath Ω J Λs Λm) (γ₂ : CapPath Ω J Λm Λe) {x : ℝ} (hx : 0 ≤ x) :
    concatFrame γ₁ γ₂ x = γ₂.frame (2 * x - 1) ∘L γ₁.frame 1 := by
  rw [concatFrame, γ₁.right _ (by linarith)]

/-- **The concatenation of two cap paths** `Λs → Λm → Λe`. -/
@[expose] def capPathConcat (γ₁ : CapPath Ω J Λs Λm) (γ₂ : CapPath Ω J Λm Λe) : CapPath Ω J Λs Λe :=
  ofFrame (concatFrame γ₁ γ₂)
    ((γ₂.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).clm_comp
      (γ₁.smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const)))
    (fun x ↦ (γ₂.frame_injective _).comp (γ₁.frame_injective _))
    (fun x v ↦ by
      simp only [concatFrame, ContinuousLinearMap.comp_apply, γ₁.complexLinear, γ₂.complexLinear])
    (fun x hx ↦ by
      unfold concatFrame
      rw [γ₂.left _ (by linarith), γ₁.left _ (by linarith), ContinuousLinearMap.id_comp])
    (fun x hx ↦ by
      unfold concatFrame
      rw [γ₂.right _ (by linarith), γ₁.right (2 * x + 1) (by linarith), γ₂.right (2 * 1 - 1) (by norm_num),
        γ₁.right (2 * 1 + 1) (by norm_num)])
    (fun x ↦ by
      rcases le_total x 0 with hx | hx
      · rw [concatFrame_of_nonpos γ₁ γ₂ hx]
        exact γ₁.plane_isLagrangian _
      · rw [concatFrame_of_nonneg γ₁ γ₂ hx, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, γ₁.map_one]
        exact γ₂.plane_isLagrangian _)
    (by
      rw [concatFrame_of_nonneg γ₁ γ₂ zero_le_one, ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, γ₁.map_one,
        γ₂.right (2 * 1 - 1) (by norm_num)]
      exact γ₂.map_one)

end Concat

/-! ### Base pairs and the existence of the strip paths -/

section BasePairs

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V}

omit [FiniteDimensional ℝ V] in
/-- The base pair `(J Λ, Λ)` is transverse. -/
theorem disjoint_map_J_self (hJ : Ω.Compatible J) {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) :
    Disjoint (Λ.map J.toLinearMap) Λ := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨y, hy, rfl⟩ hJy
  have h0 : y = 0 := lagrangian_inf_map_J_eq_bot hJ.tames hΛ hy hJy rfl
  rw [h0]
  exact map_zero _

/-- **A cap path from `Λ₀` to `J Λ₁`** for transverse Lagrangian planes `Λ₀`, `Λ₁` (through `J Λ₀`). -/
theorem exists_capPath_to_map_J (hJ : Ω.Compatible J) {Λ₀ Λ₁ : Submodule ℝ V} (hΛ₀ : Ω.IsLagrangian Λ₀)
    (hΛ₁ : Ω.IsLagrangian Λ₁) (hT : Disjoint Λ₀ Λ₁) : Nonempty (CapPath Ω J Λ₀ (Λ₁.map J.toLinearMap)) := by
  obtain ⟨γ₁⟩ := CapPath.nonempty hJ hΛ₀ (isLagrangian_map_J hJ hΛ₀) (disjoint_map_J_self hJ hΛ₀).symm
  obtain ⟨γ₂⟩ := CapPath.nonempty hJ (isLagrangian_map_J hJ hΛ₀) (isLagrangian_map_J hJ hΛ₁)
    (Submodule.disjoint_map J.injective hT)
  exact ⟨capPathConcat γ₁ γ₂⟩

omit [FiniteDimensional ℝ V] in
/-- The planes of the strip body with two constant sides. -/
theorem zPlanes_capPathRefl {Λ₀ Λ₁ : Submodule ℝ V} (hΛ₀ : Ω.IsLagrangian Λ₀) (hΛ₁ : Ω.IsLagrangian Λ₁) :
    zPlanes (capPathRefl (J := J) hΛ₀) (capPathRefl (J := J) hΛ₁) = fun b _ ↦ if b then Λ₁ else Λ₀ := by
  funext b s
  cases b
  · rw [zPlanes_false]
    change Λ₀.map ((ContinuousLinearMap.id ℝ V : V →L[ℝ] V) : V →ₗ[ℝ] V) = Λ₀
    rw [ContinuousLinearMap.coe_id, Submodule.map_id]
  · rw [zPlanes_true]
    change Λ₁.map ((ContinuousLinearMap.id ℝ V : V →L[ℝ] V) : V →ₗ[ℝ] V) = Λ₁
    rw [ContinuousLinearMap.coe_id, Submodule.map_id]

/-- **The strip body with two constant sides is the constant pair model** (invertibility). -/
theorem zOperator_capPathRefl_isInvertible {Λ₀ Λ₁ : Submodule ℝ V} (hΛ₀ : Ω.IsLagrangian Λ₀)
    (hΛ₁ : Ω.IsLagrangian Λ₁) (δ : ℝ) :
    (zOperator (capPathRefl (J := J) hΛ₀) (capPathRefl (J := J) hΛ₁) δ).IsInvertible ↔
      (pairOperator J Λ₀ Λ₁ δ).IsInvertible := by
  have h := zPlanes_capPathRefl (J := J) hΛ₀ hΛ₁
  unfold zOperator pairOperator
  generalize zPlanes (capPathRefl (J := J) hΛ₀) (capPathRefl (J := J) hΛ₁) = P at h ⊢
  subst h
  rfl

/-- An invertible operator has index `0`. -/
theorem index_eq_zero_of_isInvertible {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} (h : T.IsInvertible) : T.index = 0 := by
  obtain ⟨e, rfl⟩ := h
  exact ContinuousLinearMap.index_eq_zero_of_bijective _ e.bijective

end BasePairs

/-! ### Pairing degrees: change of basis and the base pair -/

section Degrees

theorem zmod_two_eq_one_of_ne_zero : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

theorem orientedIntersectionDegree_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    orientedIntersectionDegree (a * b) = orientedIntersectionDegree a + orientedIntersectionDegree b := by
  unfold orientedIntersectionDegree
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · have h1 : 0 < a * b := mul_pos_of_neg_of_neg ha' hb'
    simp only [h1, show ¬ 0 < a by linarith, show ¬ 0 < b by linarith, ↓reduceIte]
    decide
  · have h1 : ¬ 0 < a * b := not_lt.mpr (mul_neg_of_neg_of_pos ha' hb').le
    simp only [h1, show ¬ 0 < a by linarith, hb', ↓reduceIte]
    decide
  · have h1 : ¬ 0 < a * b := not_lt.mpr (mul_neg_of_pos_of_neg ha' hb').le
    simp only [h1, ha', show ¬ 0 < b by linarith, ↓reduceIte]
    decide
  · have h1 : 0 < a * b := mul_pos ha' hb'
    simp only [h1, ha', hb', ↓reduceIte]
    decide

theorem orientedIntersectionDegree_neg_one_pow_mul (k : ℕ) {p : ℝ} (hp : 0 < p) :
    orientedIntersectionDegree ((-1) ^ k * p) = (k : ZMod 2) := by
  unfold orientedIntersectionDegree
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, one_mul, (ZMod.natCast_eq_zero_iff_even).mpr hk]
    simp only [hp, ↓reduceIte]
  · rw [hk.neg_one_pow, neg_one_mul]
    have h1 : (k : ZMod 2) = 1 := zmod_two_eq_one_of_ne_zero _ fun h ↦
      (Nat.not_even_iff_odd.mpr hk) (ZMod.natCast_eq_zero_iff_even.mp h)
    rw [h1]
    simp only [show ¬ 0 < -p by linarith, ↓reduceIte]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of a change of basis. -/
theorem det_basisChange (β γ : Basis ι ℝ E) :
    LinearMap.det (γ.equivFun.symm.trans β.equivFun).toLinearMap = β.det γ := by
  rw [β.det_apply, ← LinearMap.det_toMatrix']
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply, Basis.toMatrix_apply]
  change β.equivFun (γ.equivFun.symm (Pi.single j 1)) i = _
  rw [Basis.equivFun_symm_single]
  rfl

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Changing the second basis** multiplies the pairing determinant by the determinant of the change: the pairing
degree changes by the degree of `β.det γ`. -/
theorem pairDegree_change (Ω : SymplecticForm V) {Λ₀ Λ₁ : Submodule ℝ V} (e : Basis ι ℝ Λ₀) (β γ : Basis ι ℝ Λ₁)
    (hβ : (symplecticBoundaryPairingMatrix Ω (basisFrame e) (basisFrame β)).det ≠ 0) :
    pairDegree Ω e γ = pairDegree Ω e β + orientedIntersectionDegree (β.det γ) := by
  let T := (γ.equivFun.symm.trans β.equivFun).toLinearMap
  have hγ : basisFrame γ = basisFrame β ∘ₗ T := by
    refine LinearMap.ext fun x ↦ ?_
    change ((γ.equivFun.symm x : Λ₁) : V) = ((β.equivFun.symm (β.equivFun (γ.equivFun.symm x)) : Λ₁) : V)
    rw [LinearEquiv.symm_apply_apply]
  have hdet : (symplecticBoundaryPairingMatrix Ω (basisFrame e) (basisFrame γ)).det =
      (symplecticBoundaryPairingMatrix Ω (basisFrame e) (basisFrame β)).det * β.det γ := by
    rw [hγ, ← LinearMap.comp_id (basisFrame e), det_symplecticBoundaryPairingMatrix_comp, LinearMap.det_id,
      det_basisChange, LinearMap.comp_id, one_mul]
  unfold pairDegree
  rw [hdet, orientedIntersectionDegree_mul hβ (β.isUnit_det γ).ne_zero]

/-- A frame `F` and its image `J F` have a positive pairing determinant (the Gram matrix of `Ω(·, J ·)`). -/
theorem det_pairing_J_pos {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : SymplecticForm V}
    {J : AlmostComplexStructure V} (hJ : Ω.Compatible J) (F : (ι → ℝ) →ₗ[ℝ] V) (hF : Injective F) :
    0 < (symplecticBoundaryPairingMatrix Ω F (J.toLinearMap ∘ₗ F)).det := by
  apply Matrix.PosDef.det_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, symplecticBoundaryPairingMatrix, LinearMap.comp_apply]
    exact hJ.associatedBilinForm_apply_swap _ _
  · have hq : star x ⬝ᵥ (symplecticBoundaryPairingMatrix Ω F (J.toLinearMap ∘ₗ F) *ᵥ x) =
        Ω (F x) (J (F x)) := by
      have h1 := symplectic_apply_right_sum Ω x (J.toLinearMap ∘ₗ F) (F x)
      rw [LinearMap.comp_apply] at h1
      rw [h1, linearMap_apply_eq_sum F x]
      simp only [symplectic_apply_sum, star_trivial, dotProduct, mulVec, symplecticBoundaryPairingMatrix,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hs := hJ.associatedBilinForm_apply_swap (F (Pi.single j 1)) (F (Pi.single i 1))
      change x i * (Ω (F (Pi.single i 1)) (J (F (Pi.single j 1))) * x j) =
        x i * (x j * Ω (F (Pi.single j 1)) (J (F (Pi.single i 1))))
      rw [hs]
      ring
    rw [hq]
    exact hJ.tames _ fun h ↦ hx (hF (h.trans (map_zero F).symm))

end Degrees

/-! ### The base pair and the swap of the two planes -/

section BaseDegree

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The degree of the base pair** `(J Λ, Λ)` for a basis `f` of `J Λ` and its image under the base path: the pairing
matrix is `-[Ω(f_i, J f_j)]`, minus a positive definite Gram matrix, so the degree is `rk mod 2`. -/
theorem pairDegree_basePathIn (hJ : Ω.Compatible J) {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ)
    (f : Basis ι ℝ (Λ.map J.toLinearMap)) :
    pairDegree Ω f (f.map (basePathIn hJ hΛ).endMap) = (Fintype.card ι : ZMod 2) := by
  have hframe : basisFrame (f.map (basePathIn hJ hΛ).endMap) = (-J.toLinearMap) ∘ₗ basisFrame f := by
    refine LinearMap.ext fun x ↦ ?_
    rw [← capPath_frame_one_basisFrame (basePathIn hJ hΛ) f x, basePathIn_frame, baseFrame_one,
      jRot_neg_pi_div_two]
    rfl
  have hM : symplecticBoundaryPairingMatrix Ω (basisFrame f) (basisFrame (f.map (basePathIn hJ hΛ).endMap)) =
      -symplecticBoundaryPairingMatrix Ω (basisFrame f) (J.toLinearMap ∘ₗ basisFrame f) := by
    rw [hframe]
    ext i j
    simp only [symplecticBoundaryPairingMatrix, Matrix.neg_apply, LinearMap.comp_apply, LinearMap.neg_apply]
    exact symplectic_neg_right Ω _ _
  unfold pairDegree
  rw [hM, Matrix.det_neg]
  exact orientedIntersectionDegree_neg_one_pow_mul _ (det_pairing_J_pos hJ _ (basisFrame_injective f))

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **Swapping the two planes** changes the pairing degree by `rk mod 2` (`Ω` is alternating). -/
theorem pairDegree_swap {V : Type*} [AddCommGroup V] [Module ℝ V] (Ω : SymplecticForm V)
    {Λ₀ Λ₁ : Submodule ℝ V} (e : Basis ι ℝ Λ₀) (f : Basis ι ℝ Λ₁)
    (hne : (symplecticBoundaryPairingMatrix Ω (basisFrame e) (basisFrame f)).det ≠ 0) :
    pairDegree Ω f e = pairDegree Ω e f + (Fintype.card ι : ZMod 2) := by
  have hM : symplecticBoundaryPairingMatrix Ω (basisFrame f) (basisFrame e) =
      -(symplecticBoundaryPairingMatrix Ω (basisFrame e) (basisFrame f)).transpose := by
    ext i j
    simp only [symplecticBoundaryPairingMatrix, Matrix.neg_apply, Matrix.transpose_apply]
    exact symplectic_swap Ω _ _
  have hpow : ((-1 : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : orientedIntersectionDegree ((-1 : ℝ) ^ Fintype.card ι) = (Fintype.card ι : ZMod 2) := by
    simpa using orientedIntersectionDegree_neg_one_pow_mul (Fintype.card ι) one_pos
  unfold pairDegree
  rw [hM, Matrix.det_neg, Matrix.det_transpose, orientedIntersectionDegree_mul hpow hne, h1, add_comm]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] in
theorem orientation_map_neg {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (g : M ≃ₗ[ℝ] N) (x : Orientation ℝ M ι) : Orientation.map ι g (-x) = -Orientation.map ι g x :=
  Module.Ray.map_neg _ x

end BaseDegree

/-! ### Gluing: base doubling, two caps, strip on a cap, cap parity -/

section Gluing

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V}

omit [FiniteDimensional ℝ V] in
variable (J) in
/-- `J` as a continuous linear automorphism (the fibre map of the base doubling). -/
@[expose] def jEquiv : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.equivOfInverse (capJ J) (-capJ J)
    (fun v ↦ by
      change -(J (J v)) = v
      rw [J.apply_apply, neg_neg])
    (fun v ↦ by
      change capJ J (-(capJ J v)) = v
      rw [map_neg]
      change -(J (J v)) = v
      rw [J.apply_apply, neg_neg])

variable (V) in
/-- **C5: the base cap has index `0`** (Seidel, proof of Lemma 11.11, (11.21)). The input cap of the base path
`J Λ → Λ` and the output cap of the base path `Λ → J Λ` glue along the constant base strip (`GZIdentity`) to a loop
of Maslov index `-rk` (`gzLoop_maslovIndex_base`); the output cap is the input cap of the same path
(`transportOut`), and the input caps of the two base paths are conjugate by `J` (`transportFibre`,
`basePathIn_plane`). Hence `2 · ind = rk - rk = 0`. -/
theorem inCap_basePathIn_index (hGZ : GZIdentity R V) (hJ : Ω.Compatible J) {Λ : Submodule ℝ V}
    (hΛ : Ω.IsLagrangian Λ) {L δ : ℝ} (hL : 3 ≤ L) (hδ : 0 ≤ δ)
    (hInv : (pairOperator J (Λ.map J.toLinearMap) Λ δ).IsInvertible) :
    (inCap R (basePathIn hJ hΛ) (firstInput hn) L δ).index = 0 := by
  have hdim : finrank ℝ V = 2 * finrank ℝ Λ := hΛ.two_mul_finrank.symm
  obtain ⟨A, hA⟩ := Excision.exists_complexEquiv (capJ J) (capJ_mul_self V J) hdim
  have hT := disjoint_map_J_self hJ hΛ
  obtain ⟨-, Λl, hΛl, hsum⟩ := hGZ (finrank ℝ Λ) hdim Ω J hJ A hA hT hT
    (capPathRefl (J := J) (isLagrangian_map_J hJ hΛ)) (capPathRefl (J := J) hΛ)
    (basePathIn hJ hΛ) (basePathOut hJ hΛ) L L δ hL hL hδ hInv hInv
  have hμ := gzLoop_maslovIndex_base R hJ hΛ A hA hL hL Λl hΛl
  have hZ := index_eq_zero_of_isInvertible
    ((zOperator_capPathRefl_isInvertible (J := J) (isLagrangian_map_J hJ hΛ) hΛ δ).mpr hInv)
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hout := ((transportOut R V) (basePathOut hJ hΛ) L δ hL0).2
  have hfib := ((transportFibre R V) (basePathOut hJ hΛ) (basePathIn hJ hΛ) (jEquiv J) (fun v ↦ rfl)
    (fun x ↦ (basePathIn_plane hJ hΛ x).trans rfl) (firstInput hn) L δ hL0).2
  rw [hZ, hout, hfib, hμ] at hsum
  linarith

variable (V) in
/-- C5 at the weights of the base modal gap `0 ≤ δ < π/2` (`pairOperator_base_isInvertible`). -/
theorem inCap_basePathIn_index_of_lt (hGZ : GZIdentity R V) (hJ : Ω.Compatible J) {Λ : Submodule ℝ V}
    (hΛ : Ω.IsLagrangian Λ) {L δ : ℝ} (hL : 3 ≤ L) (hδ : 0 ≤ δ) (hδπ : δ < Real.pi / 2) :
    (inCap R (basePathIn hJ hΛ) (firstInput hn) L δ).index = 0 :=
  inCap_basePathIn_index R V hGZ hJ hΛ hL hδ (pairOperator_base_isInvertible hJ hΛ hδ hδπ)

variable (V) in
/-- **CD-4b: two caps** (Seidel (11.9) with a constant strip): an input cap with path `γ : Λ₀ → Λ₁` and an output cap
with path `η : Λ₁ → Λ₀` of the same transverse pair glue to a loop: `ind C_in + ind C_out = rk + μ`. -/
theorem inCap_add_outCap_index (hGZ : GZIdentity R V) (hJ : Ω.Compatible J) {rk : ℕ}
    (hdim : finrank ℝ V = 2 * rk) (A : V ≃L[ℝ] (Fin rk → ℂ)) (hA : ∀ v, A (capJ J v) = Complex.I • A v)
    {Λ₀ Λ₁ : Submodule ℝ V} (hΛ₀ : Ω.IsLagrangian Λ₀) (hΛ₁ : Ω.IsLagrangian Λ₁) (hT : Disjoint Λ₀ Λ₁)
    (γ : CapPath Ω J Λ₀ Λ₁) (η : CapPath Ω J Λ₁ Λ₀) {L L' δ : ℝ} (hL : 3 ≤ L) (hL' : 3 ≤ L') (hδ : 0 ≤ δ)
    (hInv : (pairOperator J Λ₀ Λ₁ δ).IsInvertible) :
    ∃ Λl : TotallyRealLoop (Fin rk → ℂ),
      (∀ z : Circle, circlePlanes Λl z = (gzPlanes R γ η (capPathRefl (J := J) hΛ₀) (capPathRefl (J := J) hΛ₁)
        L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ))) ∧
      (inCap R γ (firstInput hn) L δ).index + (outCap R η L' δ).index = (rk : ℤ) + Λl.maslovIndex := by
  obtain ⟨-, Λl, hΛl, hsum⟩ := hGZ rk hdim Ω J hJ A hA hT hT (capPathRefl (J := J) hΛ₀)
    (capPathRefl (J := J) hΛ₁) γ η L L' δ hL hL' hδ hInv hInv
  have hZ := index_eq_zero_of_isInvertible ((zOperator_capPathRefl_isInvertible (J := J) hΛ₀ hΛ₁ δ).mpr hInv)
  refine ⟨Λl, hΛl, ?_⟩
  rw [hZ, zero_add] at hsum
  exact hsum

variable (V) in
/-- **CD-4c: strip on a cap** (Seidel, proof of Lemma 11.11, Maslov-corrected): for the strip `Z` from the pair
`(Λ₀, Λ₁)` to the base pair `(J Λ₁, Λ₁)` (side `0` along `σ₀`, side `1` constant) and any output path `η`, the two
applications of `GZIdentity` with the same output cap give
`ind C_in(γ) = ind Z + ind C_in(base) + μ(γ, η) - μ(Z, base, η)`, and `Z` is Fredholm. -/
theorem inCap_index_eq_strip (hGZ : GZIdentity R V) (hJ : Ω.Compatible J) {rk : ℕ}
    (hdim : finrank ℝ V = 2 * rk) (A : V ≃L[ℝ] (Fin rk → ℂ)) (hA : ∀ v, A (capJ J v) = Complex.I • A v)
    {Λ₀ Λ₁ : Submodule ℝ V} (hΛ₀ : Ω.IsLagrangian Λ₀) (hΛ₁ : Ω.IsLagrangian Λ₁) (hT : Disjoint Λ₀ Λ₁)
    (γ : CapPath Ω J Λ₀ Λ₁) (η : CapPath Ω J Λ₁ Λ₀) (σ₀ : CapPath Ω J Λ₀ (Λ₁.map J.toLinearMap))
    {L L' δ : ℝ} (hL : 3 ≤ L) (hL' : 3 ≤ L') (hδ : 0 ≤ δ) (hInv : (pairOperator J Λ₀ Λ₁ δ).IsInvertible)
    (hInvB : (pairOperator J (Λ₁.map J.toLinearMap) Λ₁ δ).IsInvertible) :
    (zOperator σ₀ (capPathRefl (J := J) hΛ₁) δ).IsFredholm ∧
      ∃ Λa Λb : TotallyRealLoop (Fin rk → ℂ),
        (∀ z : Circle, circlePlanes Λa z = (gzPlanes R γ η (capPathRefl (J := J) hΛ₀) (capPathRefl (J := J) hΛ₁)
          L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ))) ∧
        (∀ z : Circle, circlePlanes Λb z = (gzPlanes R (basePathIn hJ hΛ₁) η σ₀ (capPathRefl (J := J) hΛ₁)
          L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ))) ∧
        (inCap R γ (firstInput hn) L δ).index = (zOperator σ₀ (capPathRefl (J := J) hΛ₁) δ).index +
          (inCap R (basePathIn hJ hΛ₁) (firstInput hn) L δ).index + Λa.maslovIndex - Λb.maslovIndex := by
  obtain ⟨Λa, hΛa, ha⟩ := inCap_add_outCap_index R V hGZ hJ hdim A hA hΛ₀ hΛ₁ hT γ η hL hL' hδ hInv
  obtain ⟨hF, Λb, hΛb, hb⟩ := hGZ rk hdim Ω J hJ A hA hT (disjoint_map_J_self hJ hΛ₁) σ₀
    (capPathRefl (J := J) hΛ₁) (basePathIn hJ hΛ₁) η L L' δ hL hL' hδ hInv hInvB
  exact ⟨hF, Λa, Λb, hΛa, hΛb, by linarith⟩

variable (V) in
/-- **C6: the parity of an input cap** (Seidel, Lemma 11.11, generic form). Let `γ : Λ₀ → Λ₁` be a cap path of a
transverse pair carrying the orientation of a basis `e₀` of `Λ₀` to that of a basis `e₁` of `Λ₁`, and let the pair and
the base pair `(J Λ₁, Λ₁)` be invertible on intervals `|ν| < ε` with `δ < ε` (Floer's strip theorem). Then
`(ind C_in(γ) : ZMod 2) = pairDegree Ω e₀ e₁ + rk` with `rk = |ι| = dim Λ₀`. The term `rk` is the degree of the base
pair for the orientations carried by the base path (`pairDegree_basePathIn`); this is the honest generic formula, and
only the selected statements use that `rk = |Dart E|` is even. Proof: CD-4c with `σ₀ : Λ₀ → J Λ₁`
(`exists_capPath_to_map_J`), C5, Floer's strip parity for `Z` (C4), and the Maslov parities of the two glued loops
(`gzLoop_maslovIndex_even_iff_of_orientations`). -/
theorem inCap_index_mod_two (hGZ : GZIdentity R V) (hJ : Ω.Compatible J) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hdim : finrank ℝ V = 2 * Fintype.card ι) {Λ₀ Λ₁ : Submodule ℝ V} (hT : Disjoint Λ₀ Λ₁)
    (γ : CapPath Ω J Λ₀ Λ₁) (e₀ : Basis ι ℝ Λ₀) (e₁ : Basis ι ℝ Λ₁)
    (hγ : Orientation.map ι γ.endMap e₀.orientation = e₁.orientation) {L δ : ℝ} (hL : 3 ≤ L) (hδ : 0 ≤ δ)
    (hInv : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J Λ₀ Λ₁ ν).IsInvertible)
    (hInvB : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J (Λ₁.map J.toLinearMap) Λ₁ ν).IsInvertible) :
    ((inCap R γ (firstInput hn) L δ).index : ZMod 2) = pairDegree Ω e₀ e₁ + (Fintype.card ι : ZMod 2) := by
  classical
  have hΛ₀ : Ω.IsLagrangian Λ₀ := γ.plane_of_le (-1) le_rfl ▸ γ.plane_isLagrangian (-1)
  have hΛ₁ : Ω.IsLagrangian Λ₁ := γ.plane_of_ge 1 le_rfl ▸ γ.plane_isLagrangian 1
  have hι₀ : Fintype.card ι = finrank ℝ Λ₀ := by
    have := hΛ₀.two_mul_finrank
    omega
  have hι₁ : Fintype.card ι = finrank ℝ Λ₁ := by
    have := hΛ₁.two_mul_finrank
    omega
  obtain ⟨A, hA⟩ := Excision.exists_complexEquiv (capJ J) (capJ_mul_self V J) hdim
  obtain ⟨σ₀⟩ := exists_capPath_to_map_J hJ hΛ₀ hΛ₁ hT
  obtain ⟨η⟩ := CapPath.nonempty hJ hΛ₁ hΛ₀ hT.symm
  have hδI : (pairOperator J Λ₀ Λ₁ δ).IsInvertible := by
    obtain ⟨ε, hε, h⟩ := hInv
    exact h δ (by rw [abs_of_nonneg hδ]; exact hε)
  have hδB : (pairOperator J (Λ₁.map J.toLinearMap) Λ₁ δ).IsInvertible := by
    obtain ⟨ε, hε, h⟩ := hInvB
    exact h δ (by rw [abs_of_nonneg hδ]; exact hε)
  obtain ⟨hF, Λa, Λb, hΛa, hΛb, hsum⟩ :=
    inCap_index_eq_strip R V hGZ hJ hdim A hA hΛ₀ hΛ₁ hT γ η σ₀ hL hL hδ hδI hδB
  rw [inCap_basePathIn_index R V hGZ hJ hΛ₁ hL hδ hδB, add_zero] at hsum
  -- the bases along the strip `Z`
  let f := e₀.map σ₀.endMap
  let b := f.map (basePathIn hJ hΛ₁).endMap
  have hZ := zOperator_index_mod_two hJ hdim hT (disjoint_map_J_self hJ hΛ₁) σ₀ (capPathRefl (J := J) hΛ₁) hδ
    hInv hInvB hF e₀ b
  have hbr : b.map (capPathRefl (J := J) hΛ₁).endMap = b := by
    rw [capPathRefl_endMap]
    exact Basis.eq_of_apply_eq fun i ↦ rfl
  rw [hbr, pairDegree_basePathIn hJ hΛ₁ f] at hZ
  have hchange := pairDegree_change Ω e₀ e₁ b (det_pairing_basisFrame_ne_zero hΛ₀ hΛ₁ hT e₀ e₁)
  -- the Maslov parities of the two glued loops
  have hrefl₀ : Orientation.map ι (capPathRefl (J := J) hΛ₀).endMap e₀.orientation = e₀.orientation := by
    rw [capPathRefl_endMap, Orientation.map_refl]
    rfl
  have hrefl₁ (o : Orientation ℝ Λ₁ ι) : Orientation.map ι (capPathRefl (J := J) hΛ₁).endMap o = o := by
    rw [capPathRefl_endMap, Orientation.map_refl]
    rfl
  have hμa := gzLoop_maslovIndex_even_iff_of_orientations A hA hL hL Λa hΛa hι₀ hrefl₀ hγ (hrefl₁ _)
  have hμb := gzLoop_maslovIndex_even_iff_of_orientations A hA hL hL Λb hΛb hι₀
    (Basis.orientation_map e₀ σ₀.endMap).symm (Basis.orientation_map f _).symm (hrefl₁ b.orientation)
  have hkey : ((Λa.maslovIndex - Λb.maslovIndex : ℤ) : ZMod 2) = orientedIntersectionDegree (e₁.det b) := by
    rcases Orientation.eq_or_eq_neg b.orientation e₁.orientation hι₁ with hob | hob
    · have hpos : 0 < e₁.det b := (e₁.orientation_eq_iff_det_pos b).mp hob.symm
      have h0 : orientedIntersectionDegree (e₁.det b) = 0 := by
        unfold orientedIntersectionDegree
        simp only [hpos, ↓reduceIte]
      rw [h0, ZMod.intCast_eq_zero_iff_even, Int.even_sub, hμa, hμb, hob]
    · have hneg : ¬ 0 < e₁.det b := fun hpos ↦
        Module.Ray.ne_neg_self e₁.orientation (((e₁.orientation_eq_iff_det_pos b).mpr hpos).trans hob)
      have h1 : orientedIntersectionDegree (e₁.det b) = 1 := by
        unfold orientedIntersectionDegree
        simp only [hneg, ↓reduceIte]
      rw [h1]
      refine zmod_two_eq_one_of_ne_zero _ fun h ↦ ?_
      rw [ZMod.intCast_eq_zero_iff_even, Int.even_sub, hμa, hμb, hob, orientation_map_neg] at h
      rcases Orientation.eq_or_eq_neg (Orientation.map ι η.endMap e₁.orientation) e₀.orientation hι₀ with
        hX | hX
      · have h2 := h.mp hX
        rw [hX] at h2
        exact Module.Ray.ne_neg_self e₀.orientation h2.symm
      · have h2 : -Orientation.map ι η.endMap e₁.orientation = e₀.orientation := by
          rw [hX]
          exact neg_neg e₀.orientation
        have h3 := h.mpr h2
        rw [hX] at h3
        exact Module.Ray.ne_neg_self e₀.orientation h3.symm
  rw [hsum, add_sub_assoc, Int.cast_add, hZ, hchange, hkey]
  generalize pairDegree Ω e₀ e₁ = p
  generalize orientedIntersectionDegree (e₁.det b) = t
  generalize (Fintype.card ι : ZMod 2) = c
  revert p t c
  decide

variable (V) in
/-- **C6 for the output cap**: the output cap with path `γ : Λs → Λe` is the input cap of the same path
(`transportOut`), so `(ind C_out(γ) : ZMod 2) = pairDegree Ω es ee + rk`. -/
theorem outCap_index_mod_two (hGZ : GZIdentity R V) (hJ : Ω.Compatible J) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hdim : finrank ℝ V = 2 * Fintype.card ι) {Λs Λe : Submodule ℝ V} (hT : Disjoint Λs Λe)
    (γ : CapPath Ω J Λs Λe) (es : Basis ι ℝ Λs) (ee : Basis ι ℝ Λe)
    (hγ : Orientation.map ι γ.endMap es.orientation = ee.orientation) {L δ : ℝ} (hL : 3 ≤ L) (hδ : 0 ≤ δ)
    (hInv : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J Λs Λe ν).IsInvertible)
    (hInvB : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J (Λe.map J.toLinearMap) Λe ν).IsInvertible) :
    ((outCap R γ L δ).index : ZMod 2) = pairDegree Ω es ee + (Fintype.card ι : ZMod 2) := by
  rw [((transportOut R V) γ L δ (by linarith)).2]
  exact inCap_index_mod_two R V hGZ hJ hdim hT γ es ee hγ hL hδ hInv hInvB

variable (V) in
/-- The output parity read with the planes in the order of the output end (`Λe` on the side `t = 0` of the end, `Λs`
on `t = 1`): `(ind C_out(γ) : ZMod 2) = pairDegree Ω ee es` (the two `rk` cancel; `pairDegree_swap`). -/
theorem outCap_index_mod_two' (hGZ : GZIdentity R V) (hJ : Ω.Compatible J) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hdim : finrank ℝ V = 2 * Fintype.card ι) {Λs Λe : Submodule ℝ V} (hT : Disjoint Λs Λe)
    (γ : CapPath Ω J Λs Λe) (es : Basis ι ℝ Λs) (ee : Basis ι ℝ Λe)
    (hγ : Orientation.map ι γ.endMap es.orientation = ee.orientation) {L δ : ℝ} (hL : 3 ≤ L) (hδ : 0 ≤ δ)
    (hInv : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J Λs Λe ν).IsInvertible)
    (hInvB : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J (Λe.map J.toLinearMap) Λe ν).IsInvertible) :
    ((outCap R γ L δ).index : ZMod 2) = pairDegree Ω ee es := by
  have hΛs : Ω.IsLagrangian Λs := γ.plane_of_le (-1) le_rfl ▸ γ.plane_isLagrangian (-1)
  have hΛe : Ω.IsLagrangian Λe := γ.plane_of_ge 1 le_rfl ▸ γ.plane_isLagrangian 1
  rw [outCap_index_mod_two R V hGZ hJ hdim hT γ es ee hγ hL hδ hInv hInvB,
    pairDegree_swap Ω ee es (det_pairing_basisFrame_ne_zero hΛe hΛs hT.symm ee es)]
  generalize pairDegree Ω ee es = p
  generalize (Fintype.card ι : ZMod 2) = c
  revert p c
  decide

end Gluing

end JainFirst.Unconditional.Polygon.Caps.Degree
