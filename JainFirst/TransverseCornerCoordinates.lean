module

public import TauCeti.LinearAlgebra.TotallyReal.Euclidean
public import TauCeti.LinearAlgebra.TotallyReal.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinates for a transverse Lagrangian corner

A plane complementary to the real plane is the graph `S y + i y` of a unique real
matrix. Isotropy is exactly the symmetry of that matrix. Thus the symmetric chart
used by the Maslov library covers every transverse corner in these coordinates;
a diagonalization is not an additional hypothesis.

The results concern two tangent subspaces at one corner. They apply equally to a
transverse intersection and to the transported endpoint planes of a chord.
-/

public noncomputable section

open Complex Module Set TauCeti
open scoped BigOperators ComplexConjugate

namespace JainFirst.CornerCap

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The imaginary coordinate map, with real scalars. -/
def imaginaryPart : EuclideanSpace ℂ ι →ₗ[ℝ] (ι → ℝ) where
  toFun v i := (v i).im
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

/-- The real coordinate map, with real scalars. -/
def realPart : EuclideanSpace ℂ ι →ₗ[ℝ] (ι → ℝ) where
  toFun v i := (v i).re
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

omit [Fintype ι] [DecidableEq ι] in
private theorem imaginaryPart_bijective {L : Submodule ℝ (EuclideanSpace ℂ ι)}
    (hL : IsCompl (realSubspace ι) L) :
    Function.Bijective (imaginaryPart.comp L.subtype) := by
  constructor
  · apply (LinearMap.ker_eq_bot).1
    apply (Submodule.eq_bot_iff _).2
    intro v hv
    apply Subtype.ext
    apply (Submodule.disjoint_def.1 hL.disjoint) v.1
    · apply mem_realSubspace.2
      exact congrFun (LinearMap.mem_ker.1 hv)
    · exact v.2
  · intro y
    let z : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ (y i : ℂ) * Complex.I
    have hz : z ∈ realSubspace ι ⊔ L := by rw [hL.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hz
    refine ⟨⟨b, hb⟩, ?_⟩
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℂ ι ↦ (v i).im) hab
    simpa [imaginaryPart, z, mem_realSubspace.1 ha i] using hi

/-- Imaginary coordinates identify a transverse plane with the real coordinate space. -/
def imaginaryEquiv {L : Submodule ℝ (EuclideanSpace ℂ ι)}
    (hL : IsCompl (realSubspace ι) L) : L ≃L[ℝ] (ι → ℝ) :=
  (LinearEquiv.ofBijective (imaginaryPart.comp L.subtype)
    (imaginaryPart_bijective hL)).toContinuousLinearEquiv

omit [DecidableEq ι] in
/-- Imaginary coordinates of a vector in the transverse plane. -/
@[simp]
theorem imaginaryEquiv_apply {L : Submodule ℝ (EuclideanSpace ℂ ι)}
    (hL : IsCompl (realSubspace ι) L) (v : L) (i : ι) :
    imaginaryEquiv hL v i = (v.1 i).im := by
  simp [imaginaryEquiv, imaginaryPart]

/-- The real matrix whose graph is the transverse plane. -/
def cornerMatrix {L : Submodule ℝ (EuclideanSpace ℂ ι)}
    (hL : IsCompl (realSubspace ι) L) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (realPart.comp
    (L.subtype.comp (imaginaryEquiv hL).symm.toLinearMap))

private theorem cornerMatrix_mulVec {L : Submodule ℝ (EuclideanSpace ℂ ι)}
    (hL : IsCompl (realSubspace ι) L) (y : ι → ℝ) :
    (cornerMatrix hL).mulVec y = realPart ((imaginaryEquiv hL).symm y).1 :=
  LinearMap.toMatrix'_mulVec _ _

/-- Every plane complementary to the real plane lies in the matrix graph chart. -/
theorem lagrangianChart_cornerMatrix {L : Submodule ℝ (EuclideanSpace ℂ ι)}
    (hL : IsCompl (realSubspace ι) L) : (cornerMatrix hL).lagrangianChart = L := by
  apply le_antisymm
  · intro v hv
    let w := (imaginaryEquiv hL).symm (imaginaryPart v)
    have him : ∀ i, (w.1 i).im = (v i).im := by
      intro i
      exact congrFun ((imaginaryEquiv hL).apply_symm_apply (imaginaryPart v)) i
    have hre := cornerMatrix_mulVec hL (imaginaryPart v)
    have hvw : v = w.1 := by
      ext i
      apply Complex.ext
      · exact (Matrix.mem_lagrangianChart.1 hv i).trans (congrFun hre i)
      · exact (him i).symm
    exact hvw ▸ w.2
  · intro v hv
    apply Matrix.mem_lagrangianChart.2
    have h := cornerMatrix_mulVec hL (imaginaryPart v)
    have he : (imaginaryEquiv hL).symm (imaginaryPart v) = ⟨v, hv⟩ := by
      apply (imaginaryEquiv hL).injective
      exact (imaginaryEquiv hL).apply_symm_apply _
    rw [he] at h
    intro i
    exact (congrFun h i).symm

/-- Isotropy of a transverse plane forces the graph matrix to be symmetric. -/
theorem cornerMatrix_isSymm {L : Submodule ℝ (EuclideanSpace ℂ ι)}
    (hL : IsCompl (realSubspace ι) L)
    (hiso : ∀ v ∈ L, ∀ w ∈ L, (inner ℂ v w).im = 0) :
    (cornerMatrix hL).IsSymm := by
  let S := cornerMatrix hL
  have hgraph := lagrangianChart_cornerMatrix hL
  let v (j : ι) : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 fun i ↦ (S i j : ℂ) + if i = j then Complex.I else 0
  have hre (k j : ι) : (v j k).re = S k j := by
    by_cases h : k = j <;> simp [v, h]
  have him (k j : ι) : (v j k).im = if k = j then 1 else 0 := by
    by_cases h : k = j <;> simp [v, h]
  have hmem (j : ι) : v j ∈ L := by
    rw [← hgraph]
    change v j ∈ S.lagrangianChart
    exact Matrix.mem_lagrangianChart.2 fun i ↦ by simp [hre, him]
  ext i j
  have hi := hiso _ (hmem i) _ (hmem j)
  simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.im_sum,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, hre, him] at hi
  simp only [mul_neg, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hi
  change S j i = S i j
  linarith

/-- The symmetric-matrix chart covers exactly the transverse isotropic planes. -/
theorem existsUnique_symmetric_corner_chart {L : Submodule ℝ (EuclideanSpace ℂ ι)}
    (hL : IsCompl (realSubspace ι) L)
    (hiso : ∀ v ∈ L, ∀ w ∈ L, (inner ℂ v w).im = 0) :
    ∃! S : Matrix ι ι ℝ, S.IsSymm ∧ S.lagrangianChart = L := by
  refine ⟨cornerMatrix hL, ⟨cornerMatrix_isSymm hL hiso,
    lagrangianChart_cornerMatrix hL⟩, ?_⟩
  intro S hS
  exact Matrix.lagrangianChart_injective (hS.2.trans
    (lagrangianChart_cornerMatrix hL).symm)

section FirstPlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {L : Submodule ℝ E}

local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

private theorem orthonormal_complexBasis
    (hL : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) L)
    (hiso : ∀ v ∈ L, ∀ w ∈ L, (inner ℂ v w).im = 0)
    (b : OrthonormalBasis ι ℝ L) : Orthonormal ℂ (hL.complexBasis b.toBasis) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [IsMaximalTotallyReal.complexBasis_apply, OrthonormalBasis.coe_toBasis]
  apply Complex.ext
  · have h := (orthonormal_iff_ite.1 b.orthonormal) i j
    change (inner ℂ (b i : E) (b j : E)).re = _ at h
    simpa only [apply_ite,
      Complex.one_re, Complex.zero_re] using h
  · simpa only [apply_ite, Complex.one_im, Complex.zero_im, ite_self] using
      hiso (b i) (b i).2 (b j) (b j).2

/-- An orthonormal real basis of a Lagrangian plane extends to a complex orthonormal basis. -/
def lagrangianBasis
    (hL : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) L)
    (hiso : ∀ v ∈ L, ∀ w ∈ L, (inner ℂ v w).im = 0)
    (b : OrthonormalBasis ι ℝ L) : OrthonormalBasis ι ℂ E :=
  OrthonormalBasis.mk (orthonormal_complexBasis hL hiso b) (hL.complexBasis b.toBasis).span_eq.ge

/-- The complex orthonormal basis retains the prescribed vectors in the real plane. -/
@[simp]
theorem lagrangianBasis_apply
    (hL : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) L)
    (hiso : ∀ v ∈ L, ∀ w ∈ L, (inner ℂ v w).im = 0)
    (b : OrthonormalBasis ι ℝ L) (i : ι) : lagrangianBasis hL hiso b i = (b i : E) := by
  simp [lagrangianBasis]

/-- A unitary frame takes the first Lagrangian plane exactly to the real coordinate plane. -/
theorem lagrangianBasis_map
    (hL : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) L)
    (hiso : ∀ v ∈ L, ∀ w ∈ L, (inner ℂ v w).im = 0)
    (b : OrthonormalBasis ι ℝ L) :
    L.map ((lagrangianBasis hL hiso b).repr.toLinearEquiv.restrictScalars ℝ).toLinearMap =
      realSubspace ι := by
  let B := lagrangianBasis hL hiso b
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_realSubspace.2 fun i ↦ by
      simpa [B, OrthonormalBasis.repr_apply_apply] using hiso (b i) (b i).2 v hv
  · intro v hv
    refine ⟨B.repr.symm v, ?_, B.repr.apply_symm_apply v⟩
    rw [← B.sum_repr (B.repr.symm v)]
    apply Submodule.sum_mem
    intro i _
    rw [B.repr.apply_symm_apply]
    have hi : v i = ((v i).re : ℂ) := Complex.ext (by simp) (by
      simpa using mem_realSubspace.1 hv i)
    rw [hi]
    change (v i).re • B i ∈ L
    simpa [B] using L.smul_mem (v i).re (b i).2

variable [FiniteDimensional ℂ E]

omit [Fintype ι] [DecidableEq ι] in
/-- Every Lagrangian plane admits unitary real coordinates, with the actual image plane. -/
theorem exists_lagrangian_coordinates
    (hL : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) L)
    (hiso : ∀ v ∈ L, ∀ w ∈ L, (inner ℂ v w).im = 0) :
    ∃ e : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (finrank ℝ L)),
      L.map (e.toLinearEquiv.restrictScalars ℝ).toLinearMap =
        realSubspace (Fin (finrank ℝ L)) :=
  ⟨(lagrangianBasis hL hiso (stdOrthonormalBasis ℝ L)).repr,
    lagrangianBasis_map hL hiso (stdOrthonormalBasis ℝ L)⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A transverse pair of Lagrangian subspaces has unitary symmetric graph coordinates.
This is local corner data and does not assume a Hamiltonian chord. -/
theorem exists_transverse_corner_coordinates {L₀ L₁ : Submodule ℝ E}
    (h₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) L₀)
    (h₁ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) L₁)
    (hiso₀ : ∀ v ∈ L₀, ∀ w ∈ L₀, (inner ℂ v w).im = 0)
    (hiso₁ : ∀ v ∈ L₁, ∀ w ∈ L₁, (inner ℂ v w).im = 0)
    (htrans : Disjoint L₀ L₁) :
    ∃ (e : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (finrank ℝ L₀)))
      (S : Matrix (Fin (finrank ℝ L₀)) (Fin (finrank ℝ L₀)) ℝ),
      S.IsSymm ∧
        L₀.map (e.toLinearEquiv.restrictScalars ℝ).toLinearMap =
          realSubspace (Fin (finrank ℝ L₀)) ∧
        L₁.map (e.toLinearEquiv.restrictScalars ℝ).toLinearMap = S.lagrangianChart := by
  obtain ⟨e, he⟩ := exists_lagrangian_coordinates h₀ hiso₀
  have hdim : finrank ℝ E ≤ finrank ℝ L₀ + finrank ℝ L₁ := by
    rw [h₀.finrank_eq_finrank_complex, h₁.finrank_eq_finrank_complex,
      ← two_mul, finrank_real_of_complex]
  have hcompl := (Submodule.isCompl_iff_disjoint L₀ L₁ hdim).2 htrans
  have hc := Submodule.isCompl_map (e.toLinearEquiv.restrictScalars ℝ) hcompl
  rw [he] at hc
  have hi : ∀ v ∈ L₁.map (e.toLinearEquiv.restrictScalars ℝ).toLinearMap,
      ∀ w ∈ L₁.map (e.toLinearEquiv.restrictScalars ℝ).toLinearMap,
        (inner ℂ v w).im = 0 := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    simpa only [LinearEquiv.restrictScalars_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, e.inner_map_map] using hiso₁ v hv w hw
  exact ⟨e, cornerMatrix hc, cornerMatrix_isSymm hc hi, he,
    (lagrangianChart_cornerMatrix hc).symm⟩

end FirstPlane

end JainFirst.CornerCap
