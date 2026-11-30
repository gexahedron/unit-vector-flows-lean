module

public import JainFirst.Native.SliceTorusBubbles
public import JainFirst.EquatorTorusWeights
import all JainFirst.Native.SliceTorusBubbles

/-!
# The universal torus bubble coefficient on one vertex block

The weight is an integral linear character on actual relative homology, with
the standard weights `zᵢ` and `qᵢ / zᵢ` on the two hemispheres. Summing it over
the actual finite marked-disc quotient gives the three-factor Laurent potential.
Rotation transports the whole character, so the same computation holds on the
tilted support. This computation concerns disc bubbles, not the strip differential.
-/

public noncomputable section

open CategoryTheory TauCeti JainFirst.Floer JainFirst.Floer.V4 JainFirst.EquatorJacobian
open scoped BigOperators

namespace JainFirst.Native.Slice.Block.Torus

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k]

local notation "T" => cliffordTorus (Fin 3)
local notation "J₀" => potentialProductStructure (Fin 3)
local notation "R" => Laurent (Fin 3) k
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The universal unit weight on the indicated physical hemisphere. -/
def universalHemisphere (q : Fin 3 → kˣ) (v : Fin 3 × Bool) : Rˣ :=
  if v.2 then
    Units.map (algebraMap k R).toMonoidHom (q v.1) * (laurentCoordinate v.1)⁻¹
  else laurentCoordinate v.1

/-- The normalized universal character, evaluated on actual round relative homology. -/
def normalizedCharacter (q : Fin 3 → kˣ) (B : DiscClass T) : Additive Rˣ :=
  ∑ v : Fin 3 × Bool, (torusHemisphereDegree v (complexClass B) : ℤ) •
    Additive.ofMul (universalHemisphere q v)

/-- The relative character is additive on actual class sums. -/
theorem normalizedCharacter_add (q : Fin 3 → kˣ) (B C : DiscClass T) :
    normalizedCharacter q (B + C) = normalizedCharacter q B + normalizedCharacter q C := by
  simp [normalizedCharacter, map_add, add_zsmul, Finset.sum_add_distrib]

/-- The relative character assigns the multiplicative unit to the zero class. -/
theorem normalizedCharacter_zero (q : Fin 3 → kˣ) : normalizedCharacter q 0 = 0 := by
  simp [normalizedCharacter]

/-- The character has the prescribed value on each actual hemisphere class. -/
theorem normalizedCharacter_hemisphere (q : Fin 3 → kˣ) (v : Fin 3 × Bool) :
    normalizedCharacter q (hemisphere v) = Additive.ofMul (universalHemisphere q v) := by
  classical
  rw [normalizedCharacter, hemisphere, complex_roundClass, Finset.sum_eq_single v]
  · change (torusHemisphereDegree v (hemisphereClass v) : ℤ) •
      Additive.ofMul (universalHemisphere q v) = _
    rw [torusHemisphereDegree_hemisphereClass, ite_eq_left rfl, one_smul]
  · intro w _ hw
    change (torusHemisphereDegree w (hemisphereClass v) : ℤ) •
      Additive.ofMul (universalHemisphere q w) = 0
    rw [torusHemisphereDegree_hemisphereClass, ite_eq_right hw, zero_smul]
  · simp

private theorem universalHemisphere_val (q : Fin 3 → kˣ) (v : Fin 3 × Bool) :
    (universalHemisphere q v : R) =
      equatorUniversalHemisphereWeight (fun i ↦ (q i : k)) v := by
  cases v with
  | mk i b => cases b <;> simp [universalHemisphere, equatorUniversalHemisphereWeight]

/-- The universal weighted sum over the actual six-element torus evaluation fibre. -/
def universalBubbleCount (q : Fin 3 → kˣ) (p : T) : R :=
  letI := Fintype.ofFinite (MaslovTwoEvaluationFiber J₀ maslov p)
  ∑ u : MaslovTwoEvaluationFiber J₀ maslov p,
    (Additive.toMul (normalizedCharacter q u.1.val) : Rˣ).val

/-- The actual finite universal disc count is the three-factor Laurent potential. -/
theorem universalBubbleCount_eq_laurentPotential (q : Fin 3 → kˣ) (p : T) :
    universalBubbleCount q p = laurentPotential (fun i ↦ (q i : k)) := by
  calc
    _ = ∑ v : Fin 3 × Bool,
        (Additive.toMul (normalizedCharacter q (hemisphere v)) : Rˣ).val :=
      sum_maslovTwoEvaluationFiber_eq_sum J₀ maslov p (evaluationEquiv p) hemisphere
        (evaluationEquiv_class p) (fun B ↦
          (Additive.toMul (normalizedCharacter q B) : Rˣ).val)
    _ = ∑ v : Fin 3 × Bool,
        equatorUniversalHemisphereWeight (fun i ↦ (q i : k)) v := by
      simp only [normalizedCharacter_hemisphere, toMul_ofMul,
        universalHemisphere_val]
    _ = _ := sum_equatorUniversalHemisphereWeight _

/-- Transport of the full relative character to the tilted torus. -/
def rotatedNormalizedCharacter (g : Fin 3 → SO₃) (q : Fin 3 → kˣ) :
    DiscClass (TiltedTorus.movedSupport g T) → Additive Rˣ :=
  fun B ↦ normalizedCharacter q
    (Floer.TiltedTorus.classMap (TiltedTorus.productRotation g).symm
      (TiltedTorus.mapsTo_inverseRotation g T) B)

private theorem rotatedNormalizedCharacter_classMap (g : Fin 3 → SO₃)
    (q : Fin 3 → kˣ) (B : DiscClass T) :
    rotatedNormalizedCharacter g q
      (Floer.TiltedTorus.classMap (TiltedTorus.productRotation g)
        (TiltedTorus.mapsTo_rotation g T) B) = normalizedCharacter q B := by
  simp only [rotatedNormalizedCharacter]
  rw [Floer.TiltedTorus.classMap_symm]

/-- The universal coefficient computed on the actual tilted marked-disc fibre. -/
def rotatedUniversalBubbleCount (g : Fin 3 → SO₃) (q : Fin 3 → kˣ) (p : T) : R :=
  letI := Fintype.ofFinite (MaslovTwoEvaluationFiber J₀ (TiltedTorus.rotatedMaslov g T maslov)
    (movedPoint g p))
  ∑ u : MaslovTwoEvaluationFiber J₀ (TiltedTorus.rotatedMaslov g T maslov) (movedPoint g p),
    (Additive.toMul (rotatedNormalizedCharacter g q u.1.val) : Rˣ).val

/-- The tilted bubble coefficient is exactly `Wᵥ`, with no analytic or count hypothesis. -/
theorem rotatedUniversalBubbleCount_eq_laurentPotential
    (g : Fin 3 → SO₃) (q : Fin 3 → kˣ) (p : T) :
    rotatedUniversalBubbleCount g q p = laurentPotential (fun i ↦ (q i : k)) := by
  calc
    _ = ∑ v : Fin 3 × Bool,
        (Additive.toMul (rotatedNormalizedCharacter g q
          (Floer.TiltedTorus.classMap (TiltedTorus.productRotation g)
            (TiltedTorus.mapsTo_rotation g T) (hemisphere v))) : Rˣ).val :=
      sum_maslovTwoEvaluationFiber_eq_sum J₀ (TiltedTorus.rotatedMaslov g T maslov)
        (movedPoint g p) (rotatedEvaluationEquiv g p) _ (rotatedEvaluationEquiv_class g p)
          (fun B ↦ (Additive.toMul (rotatedNormalizedCharacter g q B) : Rˣ).val)
    _ = ∑ v : Fin 3 × Bool,
        equatorUniversalHemisphereWeight (fun i ↦ (q i : k)) v := by
      simp only [rotatedNormalizedCharacter_classMap, normalizedCharacter_hemisphere,
        toMul_ofMul, universalHemisphere_val]
    _ = _ := sum_equatorUniversalHemisphereWeight _

end JainFirst.Native.Slice.Block.Torus
