module

public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveParity
public import JainFirst.PaperFaithful.Pearl2.ZeroClass
import all JainFirst.PaperFaithful.Pearl2.ZeroClass
import all JainFirst.PaperFaithful.Pearl.Classical
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.Floer.V5.Cards.Morse3Projective

/-!
# Native zero-class Morse parity from actual projective flow slices

The native carrier and its exhaustive empty-disc-to-trajectory equivalences are
explicit inputs. The only symmetry input is the actual field's derivative
equivariance under the concrete projective coordinate reflections. The native
rigid index theorem excludes all wrong-degree zero-class fibres. In the remaining
degree, native finiteness transfers through the actual fibre equivalence, and
the geometric reflection involution proves parity zero.

The actual negative-gradient trajectory direction is output-to-input: when the
cohomological zero-class equation is `z = i + 1`, the slice runs from z to i.
No native Morse parity, weighted differential vanishing, or hlocal premise occurs.
-/

public noncomputable section

open Function Projectivization Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

/-- LI02/AD04, adaptation. The actual zero-class unary parity vanishes after an
exhaustive identification of its pure-flow configurations with finite actual
RP3 negative-gradient slices. Finiteness follows from the native family; the
Morse parity conclusion itself is not a premise. -/
theorem trineMorseParity_of_projectiveSlices
    {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (D : Pearl.OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (hf : D.FiniteFibres) (hJ : trineProductForm.Tames J)
    (discs : ∀ n x z, D.moduli n x z →
      List (HolomorphicDisc triangleModel triangle J))
    (hclass : OperationFamily.DiscClassAccounting D discs)
    (hindex : D.RigidIndex FloerCountData.trinePearlDegree
      trineRelativeMaslov.hom.toAddMonoidHom)
    {X : (x : ℙ ℝ (Fin 4 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x}
    (hX : IsAdaptedPseudoGradient Floer.V5.Morse3.rp3Function X)
    (he : ∀ (b : Fin 4) x, mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (projectiveReflection b) x (X x) = X (projectiveReflection b x))
    (e : ∀ i z : Fin 4, i.val + 1 = z.val →
      {c : D.moduli 1 ![i] z // nonconstantTriangleDiscs (discs 1 ![i] z c) = []} ≃
        hX.morseTrajectorySlice (Floer.V5.Morse3.coordinateLine z)
          (Floer.V5.Morse3.coordinateLine i)) :
    Pearl.TrineMorseParity D hf := by
  let filtered := fun n x z (c : D.moduli n x z) ↦ nonconstantTriangleDiscs (discs n x z c)
  have hfiltered := OperationFamily.discClassAccounting_nonconstantDiscs D discs hclass
  have hnc := OperationFamily.nonconstantDiscs_filtered D discs
  intro i z
  by_cases hz : i.val + 1 = z.val
  · let : Finite (D.moduli 1 ![i] z) := hf 1 ![i] z
    let eiz := e i z hz
    let : Finite (hX.morseTrajectorySlice (Floer.V5.Morse3.coordinateLine z)
        (Floer.V5.Morse3.coordinateLine i)) := Finite.of_equiv _ eiz
    rw [OperationFamily.zeroClassCoefficient_eq_emptyDiscs D filtered hf hJ hfiltered hnc,
      Nat.card_congr eiz]
    exact projectiveTrajectorySlice_count_zero hX i (he i) z
      (projective_coordinateLine_ne (by intro h; subst z; omega))
  · have hempty : IsEmpty {c : D.moduli 1 ![i] z // D.relClass 1 ![i] z c = 0} := by
      refine ⟨fun c ↦ hz ?_⟩
      have hd := (hindex 1 ![i] z c.val).2.1
      simp only [c.property, map_zero] at hd
      simp [FloerCountData.trinePearlDegree] at hd
      omega
    let := hempty
    rw [Pearl.OperationFamily.counts_coefficient D hf]
    simp

end JainFirst.PaperFaithful.Pearl2
