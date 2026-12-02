module

public import JainFirst.Pairwise.NativePolarOverlap
public import JainFirst.Pairwise.SpherePolarCapTopology

/-! # The topology of spherical bands

A signed height band on the native sphere is explicitly an interval times
a circle. Its product with the planar parameter is therefore path connected.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContinuousMap

namespace JainFirst.Pairwise.SpherePolarCapTopology

open SphereCylinder

set_option backward.isDefEq.respectTransparency false

/-- The open spherical band between two signed heights. -/
def polarBand (sign a b : ℝ) : Opens UnitSphere :=
  ⟨{p | a < sign * (p : Vec3) 2 ∧ sign * (p : Vec3) 2 < b},
    isOpen_Ioo.preimage (show Continuous (fun p : UnitSphere => sign * (p : Vec3) 2)
      from by fun_prop)⟩

def polarBandHeight {sign a b : ℝ} (hsign : sign ^ 2 = 1) (ha : 0 < a) (hb : b < 1) :
    C(Ioo a b, heightDomain) where
  toFun t := ⟨sign * t.val, by
    rcases sq_eq_one_iff.mp hsign with rfl | rfl
    · constructor <;> nlinarith [t.property.1, t.property.2]
    · constructor <;> nlinarith [t.property.1, t.property.2]⟩
  continuous_toFun := by fun_prop

theorem polarBandHeight_isEmbedding {sign a b : ℝ} (hsign : sign ^ 2 = 1)
    (ha : 0 < a) (hb : b < 1) : IsEmbedding (polarBandHeight hsign ha hb) := by
  let recover : heightDomain → ℝ := fun h => sign * (h : ℝ)
  have he : recover ∘ polarBandHeight hsign ha hb = Subtype.val := by
    funext t
    change sign * (sign * t.val) = t.val
    rw [← mul_assoc, ← pow_two, hsign, one_mul]
  apply IsEmbedding.of_comp (polarBandHeight hsign ha hb).continuous
    (show Continuous recover from by fun_prop)
  rw [he]
  exact IsEmbedding.subtypeVal

def polarBandMap {sign a b : ℝ} (hsign : sign ^ 2 = 1) (ha : 0 < a) (hb : b < 1) :
    C(Ioo a b × Circle, polarBand sign a b) where
  toFun p := ⟨nativeCirclePoint (polarBandHeight hsign ha hb p.1, p.2), by
    change a < sign * (sign * p.1.val) ∧ sign * (sign * p.1.val) < b
    rw [← mul_assoc, ← pow_two, hsign, one_mul]
    exact ⟨p.1.property.1, p.1.property.2⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact nativeCirclePoint_isOpenEmbedding.continuous.comp
      (((polarBandHeight hsign ha hb).continuous.comp continuous_fst).prodMk continuous_snd)

theorem polarBandMap_isEmbedding {sign a b : ℝ} (hsign : sign ^ 2 = 1)
    (ha : 0 < a) (hb : b < 1) : IsEmbedding (polarBandMap hsign ha hb) := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  exact nativeCirclePoint_isOpenEmbedding.isEmbedding.comp
    ((polarBandHeight_isEmbedding hsign ha hb).prodMap IsEmbedding.id)

theorem polarBandMap_surjective {sign a b : ℝ} (hsign : sign ^ 2 = 1)
    (ha : 0 < a) (hb : b < 1) : Function.Surjective (polarBandMap hsign ha hb) := by
  intro p
  have hp : (p.val : Vec3) 2 ∈ Ioo (-1 : ℝ) 1 := by
    have hl := p.property.1
    have hu := p.property.2
    rcases sq_eq_one_iff.mp hsign with rfl | rfl <;> constructor <;> nlinarith
  have hpr : p.val ∈ range nativeCirclePoint := by rw [nativeCirclePoint_range]; exact hp
  obtain ⟨⟨h, c⟩, he⟩ := hpr
  let t : Ioo a b := ⟨sign * (p.val : Vec3) 2, p.property⟩
  have hh : polarBandHeight hsign ha hb t = h := by
    apply Subtype.ext
    change sign * (sign * (p.val : Vec3) 2) = (h : ℝ)
    rw [← mul_assoc, ← pow_two, hsign, one_mul, ← he]
    rfl
  refine ⟨(t, c), Subtype.ext ?_⟩
  change nativeCirclePoint (polarBandHeight hsign ha hb t, c) = p.val
  rw [hh]
  exact he

def polarBandHomeomorph {sign a b : ℝ} (hsign : sign ^ 2 = 1)
    (ha : 0 < a) (hb : b < 1) : (Ioo a b × Circle) ≃ₜ polarBand sign a b :=
  (polarBandMap_isEmbedding hsign ha hb).toHomeomorphOfSurjective
    (polarBandMap_surjective hsign ha hb)

theorem polarBand_pathConnected {sign a b : ℝ} (hsign : sign ^ 2 = 1)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) : PathConnectedSpace (polarBand sign a b) := by
  let : ContractibleSpace (Ioo a b) :=
    (convex_Ioo a b).contractibleSpace ⟨(a + b) / 2, by constructor <;> linarith⟩
  exact (polarBandHomeomorph hsign ha hb).pathConnectedSpace

theorem polarBandProduct_pathConnected {sign a b : ℝ} (hsign : sign ^ 2 = 1)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) : PathConnectedSpace (ℝ × polarBand sign a b) := by
  let := polarBand_pathConnected hsign ha hab hb
  infer_instance

end JainFirst.Pairwise.SpherePolarCapTopology
