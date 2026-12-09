module

public import JainFirst.Native.SliceCornerBubbles
public import JainFirst.J0ProductDiscs
public import JainFirst.J0TriangleDiscCompactness
public import JainFirst.Floer.V4.Cards.PotentialArea
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.TiltedTorusNaturality
import all JainFirst.TiltedTorusTransport
import all JainFirst.Floer.Disc

/-!
# Actual disc component index bounds on the vertex block

Every nonconstant product-complex disc on either block boundary has Maslov
index at least two. The torus proof uses the nonnegative hemisphere coordinates
of actual holomorphic discs, and inverse rotation transports it to the tilted
torus. The trine proof uses its already proved integral area/Maslov comparison.

These are component bounds for C7, not stable extraction or an assertion that
the component indices of an arbitrary limit sum to its strip Fredholm index.
No regularity theorem about strips is assumed here.
-/

public noncomputable section

open Function Metric Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "T" => cliffordTorus (Fin 3)
local notation "J₀" => potentialProductStructure (Fin 3)

/-- Every actual integral torus relative class has even Maslov index. -/
theorem torus_maslov_even (B : DiscClass T) : Even (Torus.maslov B) := by
  rw [even_iff_two_dvd, Torus.maslov, equatorTorusRelativeMaslov_eq_sum]
  exact dvd_mul_right _ _

private theorem torus_disc_maslov_formula (u : HolomorphicDisc (sphereProductModel (Fin 3))
    T J₀) :
    Torus.maslov u.val.relClass =
      2 * ∑ v : Fin 3 × Bool, hemisphereDegree v.2 (Torus.complexDisc u v.1).relClass := by
  rw [Torus.maslov, ← Torus.complexDisc_class, equatorTorusRelativeMaslov_eq_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ (Torus.complexDisc u).degree_relClass v

/-- The actual torus discs have nonnegative geometric Maslov index. -/
theorem torus_disc_maslov_nonneg
    (u : HolomorphicDisc (sphereProductModel (Fin 3)) T J₀) :
    0 ≤ Torus.maslov u.val.relClass := by
  rw [torus_disc_maslov_formula]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun v _ ↦ (Torus.complexDisc u v.1).hemisphereDegree_nonneg v.2)

private theorem torus_disc_constant_of_maslov_zero
    (u : HolomorphicDisc (sphereProductModel (Fin 3)) T J₀)
    (hμ : Torus.maslov u.val.relClass = 0) : ¬u.val.Nonconstant := by
  have hs : ∑ v : Fin 3 × Bool,
      (hemisphereDegree v.2 (Torus.complexDisc u v.1).relClass : ℤ) = 0 := by
    have h := (torus_disc_maslov_formula u).symm.trans hμ
    change (2 : ℤ) * (∑ v : Fin 3 × Bool,
      (hemisphereDegree v.2 (Torus.complexDisc u v.1).relClass : ℤ)) = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hd (v : Fin 3 × Bool) :
      (hemisphereDegree v.2 (Torus.complexDisc u v.1).relClass : ℤ) = 0 := by
    apply le_antisymm _ ((Torus.complexDisc u v.1).hemisphereDegree_nonneg v.2)
    calc
      _ ≤ ∑ w : Fin 3 × Bool,
          (hemisphereDegree w.2 (Torus.complexDisc u w.1).relClass : ℤ) :=
        Finset.single_le_sum
          (fun w _ ↦ (Torus.complexDisc u w.1).hemisphereDegree_nonneg w.2)
          (Finset.mem_univ v)
      _ = 0 := hs
  rintro ⟨z, w, hzw⟩
  apply hzw
  apply (potentialSphereCoordinates (Fin 3)).injective
  funext i
  obtain ⟨c, hc⟩ := (Torus.complexDisc u i).exists_eqOn_const (hd (i, false))
    (hd (i, true))
  exact (hc z.property).trans (hc w.property).symm

/-- A nonconstant actual Clifford torus disc costs at least two Maslov units. -/
theorem torus_disc_two_le_maslov
    (u : HolomorphicDisc (sphereProductModel (Fin 3)) T J₀) (hu : u.val.Nonconstant) :
    2 ≤ Torus.maslov u.val.relClass := by
  have hn := torus_disc_maslov_nonneg u
  have hne : Torus.maslov u.val.relClass ≠ 0 :=
    fun h ↦ torus_disc_constant_of_maslov_zero u h hu
  have he := (torus_maslov_even u.val.relClass).two_dvd
  omega

private theorem inverseRotation_preserves_structure
    (g : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    SmoothAlmostComplexStructure.pullback (TiltedTorus.productRotation g).symm J₀ = J₀ := by
  have h := pullback_symm_pullback (TiltedTorus.productRotation g) J₀
  rw [TiltedTorus.pullback_productRotation_J₀] at h
  exact h

/-- Every integral relative class on the rotated torus has even transported Maslov index. -/
theorem moved_torus_maslov_even
    (g : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (B : DiscClass (TiltedTorus.movedSupport g T)) :
    Even (TiltedTorus.rotatedMaslov g T Torus.maslov B) :=
  torus_maslov_even _

/-- The lower block boundary has the same two-unit cost, for all disc classes. -/
theorem moved_torus_disc_two_le_maslov
    (g : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u : HolomorphicDisc (sphereProductModel (Fin 3)) (TiltedTorus.movedSupport g T) J₀)
    (hu : u.val.Nonconstant) :
    2 ≤ TiltedTorus.rotatedMaslov g T Torus.maslov u.val.relClass := by
  let v : HolomorphicDisc (sphereProductModel (Fin 3)) T J₀ :=
    ⟨Floer.TiltedTorus.mapDisc (TiltedTorus.productRotation g).symm
      (TiltedTorus.mapsTo_inverseRotation g T) u.val,
      Floer.TiltedTorus.holomorphic_mapDisc _ _ (by
        rw [inverseRotation_preserves_structure]
        exact u.property)⟩
  have hv : v.val.Nonconstant := by
    obtain ⟨z, w, hzw⟩ := hu
    exact ⟨z, w, fun h ↦ hzw ((TiltedTorus.productRotation g).symm.injective h)⟩
  have h := torus_disc_two_le_maslov v hv
  simpa only [v, Floer.TiltedTorus.relClass_mapDisc, TiltedTorus.rotatedMaslov] using h

/-- The upper block boundary also has the two-unit cost, using the actual disc integral. -/
theorem triangle_disc_two_le_maslov
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure)
    (hu : u.val.Nonconstant) : 2 ≤ trineRelativeMaslov u.val.relClass := by
  have harea := triangleProduct_two_pi_le_disc_area u hu
  rw [triangleDisc_area_eq_pi_mul_maslov] at harea
  have hμ : (2 : ℝ) ≤ (trineRelativeMaslov u.val.relClass : ℝ) := by
    nlinarith [Real.pi_pos]
  exact_mod_cast hμ

end JainFirst.Native.Slice.Block
