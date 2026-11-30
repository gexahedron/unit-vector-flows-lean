module

public import JainFirst.PaperFaithful.Pearl2.MorseCupLinear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import all JainFirst.PaperFaithful.Pearl2.MorseCupLinear

/-!
# Transversality of the actual fixed projective cup flags

Use the actual projective chart in which the output leading coefficient is
one. The derivative of the three independent flag equations is their linear
constraint map restricted to variations with zero leading coordinate. Its
kernel is zero, and every equation variation has a preimage after subtracting
the explicit monic polynomial. This gives the actual affine normal derivative
as a continuous linear isomorphism. No native Y-tree or continuation comparison
is inferred from this finite-dimensional transversality statement.
-/

public noncomputable section

open Function Projectivization Set TauCeti
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.Cup

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- LI02/AD04, adaptation. The actual tangent inclusion for the projective
chart normalized by leading coordinate one. Its inserted leading variation is zero. -/
@[expose] def insertTangent (z : Fin 4) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 4 → ℝ where
  toFun v := Fin.insertNth z 0 v
  map_add' v w := by
    ext b
    refine Fin.succAboveCases z ?_ (fun k ↦ ?_) b <;> simp
  map_smul' r v := by
    ext b
    refine Fin.succAboveCases z ?_ (fun k ↦ ?_) b <;> simp

/-- LI02/AD04, adaptation. The actual space of independent flag-equation
values. In compatible degrees its dimension three is proved below. -/
abbrev NormalTarget (i j z : Fin 4) := (constraintMap i j z).range

/-- LI02/AD04, adaptation. The literal spatial linearization of the actual
flag equations on the normalized projective affine slice. -/
@[expose] def normalLinearMap (i j z : Fin 4) :
    (Fin 3 → ℝ) →ₗ[ℝ] NormalTarget i j z :=
  (constraintMap i j z).rangeRestrict.comp (insertTangent z)

/-- LI02/AD04, adaptation. No nonzero affine tangent variation lies in the
kernel of the actual flag equations. The homogeneous kernel is exactly the
monic solution line, which is transverse to the affine slice. -/
theorem normalLinearMap_injective (i j z : Fin 4) (h : i.val + j.val = z.val) :
    Injective (normalLinearMap i j z) := by
  apply LinearMap.ker_eq_bot.1
  apply (Submodule.eq_bot_iff _).2
  intro v hv
  have hv₀ := congrArg Subtype.val (LinearMap.mem_ker.1 hv)
  have hker : insertTangent z v ∈ (constraintMap i j z).ker :=
    LinearMap.mem_ker.2 hv₀
  rw [constraintMap_ker i j z h] at hker
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hker
  have hr₀ : r = 0 := by
    simpa [insertTangent, polynomialCoefficients_leading i j z h] using congrFun hr z
  have hv' : insertTangent z v = 0 := by rw [← hr, hr₀, zero_smul]
  ext k
  have hk := congrFun hv' (z.succAbove k)
  simpa [insertTangent] using hk

/-- LI02/AD04, adaptation. Every actual normal-equation variation is realized
by an affine tangent variation. Subtracting the leading multiple of the actual
monic solution retains all equation values and makes the leading variation zero. -/
theorem normalLinearMap_surjective (i j z : Fin 4) (h : i.val + j.val = z.val) :
    Surjective (normalLinearMap i j z) := by
  intro y
  obtain ⟨a, ha⟩ := y.property
  let v : Fin 3 → ℝ := fun k ↦
    a (z.succAbove k) - a z * polynomialCoefficients i j (z.succAbove k)
  have hv : insertTangent z v = a - a z • polynomialCoefficients i j := by
    ext b
    refine Fin.succAboveCases z ?_ (fun k ↦ ?_) b
    · simp [insertTangent, polynomialCoefficients_leading i j z h]
    · simp [insertTangent, v, Pi.smul_apply, smul_eq_mul]
  have hp : (constraintMap i j z) (polynomialCoefficients i j) = 0 := by
    apply LinearMap.mem_ker.1
    rw [constraintMap_ker i j z h]
    exact Submodule.subset_span (Set.mem_singleton_iff.2 rfl)
  refine ⟨v, Subtype.ext ?_⟩
  change (constraintMap i j z) (insertTangent z v) = y.val
  rw [hv, map_sub, map_smul, hp, smul_zero, sub_zero, ha]

/-- CE01/LI02/AD04, construction-existence and adaptation. The actual affine
normal derivative is an explicitly justified linear isomorphism onto the actual
normal-equation space, in every compatible generator degree. -/
def normalLinearEquiv (i j z : Fin 4) (h : i.val + j.val = z.val) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] NormalTarget i j z :=
  LinearEquiv.ofBijective (normalLinearMap i j z)
    ⟨normalLinearMap_injective i j z h, normalLinearMap_surjective i j z h⟩

/-- LI02/AD04, adaptation. The normal space has dimension three, so no
inactive zero equation is counted as an independent geometric constraint. -/
theorem finrank_normalTarget (i j z : Fin 4) (h : i.val + j.val = z.val) :
    Module.finrank ℝ (NormalTarget i j z) = 3 := constraintMap_rank i j z h

/-- LI02/AD04, adaptation. The actual fixed flag equations evaluated in the
actual output projective ratio chart, with leading homogeneous coefficient one. -/
@[expose] def affineNormalMap (i j z : Fin 4) (a : Fin 3 → ℝ) : NormalTarget i j z :=
  (constraintMap i j z).rangeRestrict (Fin.insertNth z 1 a)

private theorem insertOne_eq_single_add (z : Fin 4) (a : Fin 3 → ℝ) :
    Fin.insertNth z 1 a = Pi.single z 1 + insertTangent z a := by
  ext b
  refine Fin.succAboveCases z ?_ (fun k ↦ ?_) b <;>
    simp [insertTangent, Fin.succAbove_ne]

private theorem affineNormalMap_eq_const_add (i j z : Fin 4) (a : Fin 3 → ℝ) :
    affineNormalMap i j z a =
      (constraintMap i j z).rangeRestrict (Pi.single z 1) + normalLinearMap i j z a := by
  rw [affineNormalMap, insertOne_eq_single_add, map_add]
  rfl

/-- LI02/AD04, adaptation. This is the actual derivative of the actual
affine flag-equation map, not a rank assertion about an unrelated matrix. -/
theorem hasFDerivAt_affineNormalMap (i j z : Fin 4) (a : Fin 3 → ℝ) :
    HasFDerivAt (affineNormalMap i j z)
      (normalLinearMap i j z).toContinuousLinearMap a := by
  have he : affineNormalMap i j z = fun v ↦
      (constraintMap i j z).rangeRestrict (Pi.single z 1) +
        (normalLinearMap i j z).toContinuousLinearMap v := by
    funext v
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      affineNormalMap_eq_const_add i j z v
  rw [he]
  exact (normalLinearMap i j z).toContinuousLinearMap.hasFDerivAt.const_add
    ((constraintMap i j z).rangeRestrict (Pi.single z 1))

/-- LI02/AD04, adaptation. The actual derivative of the actual normalized
flag equations is bijective at every point of the affine chart. -/
theorem bijective_fderiv_affineNormalMap (i j z : Fin 4)
    (h : i.val + j.val = z.val) (a : Fin 3 → ℝ) :
    Bijective (fderiv ℝ (affineNormalMap i j z) a) := by
  rw [(hasFDerivAt_affineNormalMap i j z a).fderiv]
  constructor
  · simpa only [LinearMap.coe_toContinuousLinearMap'] using
      normalLinearMap_injective i j z h
  · simpa only [LinearMap.coe_toContinuousLinearMap'] using
      normalLinearMap_surjective i j z h

/-- LI02/AD04, adaptation. The actual open anchor set retains both input
flag pivots and the output leading coordinate in the normalized projective chart. -/
@[expose] def normalAnchorSet (i j z : Fin 4) : Set (ℙ ℝ (Fin 4 → ℝ)) :=
  {p | valueDiffeomorph p ∈ affineOpen i ∧
    reverseValueDiffeomorph p ∈ affineOpen j ∧ p ∈ affineOpen z}

/-- LI02/AD04, adaptation. These are actual open projective conditions,
not formal nonzero labels attached to the unique solution. -/
theorem isOpen_normalAnchorSet (i j z : Fin 4) : IsOpen (normalAnchorSet i j z) :=
  ((isOpen_affineOpen i).preimage valueDiffeomorph.continuous).inter
    (((isOpen_affineOpen j).preimage reverseValueDiffeomorph.continuous).inter
      (isOpen_affineOpen z))

/-- LI02/AD04, adaptation. The actual unique incidence point retains every
open anchor used by the normal-coordinate transversality certificate. -/
theorem flagPoint_mem_normalAnchorSet (i j z : Fin 4) (h : i.val + j.val = z.val) :
    flagPoint i j z h ∈ normalAnchorSet i j z := by
  have hp := flagPoint_mem i j z h
  exact ⟨hp.1.1, hp.2.1.1, hp.2.2.1⟩

/-- LI02/AD04, adaptation. On the actual open anchor set, the complete
three-flag incidence is exactly the zero set of the actual affine normal map. -/
theorem flagCondition_iff_affineNormalMap_zero (i j z : Fin 4)
    (p : ℙ ℝ (Fin 4 → ℝ)) (hp : p ∈ normalAnchorSet i j z) :
    FlagCondition i j z p ↔ affineNormalMap i j z (affineChart z p) = 0 := by
  let a : Fin 4 → ℝ := Fin.insertNth z 1 (affineChart z p)
  have ha : a ≠ 0 := Fin.insertNth_one_ne_zero z _
  have hpz : p ∈ (affineChart (K := ℝ) z).source := by
    rw [affineChart_source]
    exact hp.2.2
  have he : mk ℝ a ha = p := by
    simpa only [affineChart_symm_apply] using (affineChart z).left_inv hpz
  have hl : (vandermonde a) i ≠ 0 := by
    have hi := hp.1
    rw [← he] at hi
    simpa [valueDiffeomorph, coe_mapDiffeomorph, map_mk, mk_mem_affineOpen_iff] using hi
  have hr : (vandermonde a) j.rev ≠ 0 := by
    have hj := hp.2.1
    rw [← he] at hj
    simpa [reverseValueDiffeomorph, coe_mapDiffeomorph, map_mk, mk_mem_affineOpen_iff,
      reverseValues, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply] using hj
  have hz : a z ≠ 0 := by simp [a]
  have hflag : FlagCondition i j z p ↔ LinearCondition i j z a := by
    rw [← he, flagCondition_mk_iff]
  rw [hflag]
  change LinearCondition i j z a ↔ (constraintMap i j z).rangeRestrict a = 0
  constructor
  · intro hflag
    apply Subtype.ext
    apply LinearMap.mem_ker.1
    exact (mem_constraintMap_ker_iff i j z a).2
      ⟨hflag.1.2, hflag.2.1.2, hflag.2.2.2⟩
  · intro hnormal
    have hk : a ∈ (constraintMap i j z).ker :=
      LinearMap.mem_ker.2 (congrArg Subtype.val hnormal)
    obtain ⟨h₁, h₂, h₃⟩ := (mem_constraintMap_ker_iff i j z a).1 hk
    exact ⟨⟨hl, h₁⟩, ⟨hr, h₂⟩, ⟨hz, h₃⟩⟩

/-- LI02/AD04, adaptation. A complete actual affine normal transversality
certificate for the isolated projective Y-node: actual open anchors, the exact
local equation for the full incidence, and a bijective actual derivative into
the proved three-dimensional normal space. No native fibre comparison is assumed. -/
theorem flagPoint_normalTransversality (i j z : Fin 4) (h : i.val + j.val = z.val) :
    IsOpen (normalAnchorSet i j z) ∧
      flagPoint i j z h ∈ normalAnchorSet i j z ∧
      (∀ p ∈ normalAnchorSet i j z,
        FlagCondition i j z p ↔ affineNormalMap i j z (affineChart z p) = 0) ∧
      Module.finrank ℝ (NormalTarget i j z) = 3 ∧
      (∀ a : Fin 3 → ℝ,
        HasFDerivAt (affineNormalMap i j z)
            (normalLinearMap i j z).toContinuousLinearMap a ∧
          Bijective (fderiv ℝ (affineNormalMap i j z) a)) :=
  ⟨isOpen_normalAnchorSet i j z, flagPoint_mem_normalAnchorSet i j z h,
    flagCondition_iff_affineNormalMap_zero i j z, finrank_normalTarget i j z h,
    fun a ↦ ⟨hasFDerivAt_affineNormalMap i j z a,
      bijective_fderiv_affineNormalMap i j z h a⟩⟩

end JainFirst.PaperFaithful.Pearl2.Cup
