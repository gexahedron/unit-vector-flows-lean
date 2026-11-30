module

public import JainFirst.PaperFaithful.Pearl2.RoundUnarySupport
import all JainFirst.PaperFaithful.Pearl2.RoundUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier

/-!
# Actual one-disc unary transport between Morse fields with the same flags

The original marked disc is retained. Each new half-trajectory is the
complete flow of the alternate field from that disc's physical node.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.RoundUnary

open FirstUnaryStrings MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "Φ" => trineShearMorseField_adapted.flow
local notation "p" k => trineShearMorsePoint k

/-- Actual positive configurations with one marked disc and the two
exterior rays in the specified field. -/
structure SingleFor (X : (q : TrineLevel) → TangentSpace 𝕀 q) (i z : Fin 4) where
  disc : MarkedOrbit
  output : BackwardEdge X (disc.eval 0) (p z)
  input : ForwardEdge X (disc.eval 1) (p i)

section

variable {X : (q : TrineLevel) → TangentSpace 𝕀 q}
variable (hX : IsAdaptedPseudoGradient trineShearMorseFunction X)
variable (hs : ∀ (i : Fin 4) (q : TrineLevel),
  q ∈ hX.flow.stableSet (p i) ↔ q ∈ (Φ).stableSet (p i))
variable (hu : ∀ (z : Fin 4) (q : TrineLevel),
  q ∈ hX.flow.unstableSet (p z) ↔ q ∈ (Φ).unstableSet (p z))

private def toLegacySingle {i z : Fin 4} (a : SingleFor X i z) : RoundUnary.String i z 0 where
  disc _ := a.disc
  duration := Fin.elim0
  attachment j := j.elim0
  output := HalfTrajectory.ofFlow trineShearMorseField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 ((hu z _).1
      (Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto hX isPreconnected_Iic a.output (Iic_mem_atBot 0)))))
  input := HalfTrajectory.ofFlow trineShearMorseField_adapted (Ici_mem_atTop 0)
    (Flow.mem_stableSet.1 ((hs i _).1
      (Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto hX isPreconnected_Ici a.input (Ici_mem_atTop 0)))))

private def fromLegacySingle {i z : Fin 4} (a : RoundUnary.String i z 0) : SingleFor X i z where
  disc := a.disc 0
  output := HalfTrajectory.ofFlow hX (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 ((hu z _).2 (Flow.mem_unstableSet.2
      (HalfTrajectory.flow_tendsto trineShearMorseField_adapted isPreconnected_Iic a.output
        (Iic_mem_atBot 0)))))
  input := HalfTrajectory.ofFlow hX (Ici_mem_atTop 0)
    (Flow.mem_stableSet.1 ((hs i _).2 (Flow.mem_stableSet.2
      (HalfTrajectory.flow_tendsto trineShearMorseField_adapted isPreconnected_Ici a.input
        (Ici_mem_atTop 0)))))

include hX in
private theorem singleFor_eq_of_disc {i z : Fin 4} (a b : SingleFor X i z) (he : a.disc = b.disc) :
    a = b := by
  obtain ⟨d, ao, ai⟩ := a
  obtain ⟨e, bo, bi⟩ := b
  change d = e at he
  subst e
  rw [HalfTrajectory.eq_of_same_node hX isPreconnected_Iic ao bo,
    HalfTrajectory.eq_of_same_node hX isPreconnected_Ici ai bi]

/-- The disc orbit is unchanged and both actual rays are rebuilt by
the chosen field's complete flow at the same boundary evaluations. -/
def singleOfFlagsEquiv (i z : Fin 4) : SingleFor X i z ≃ RoundUnary.String i z 0 :=
  ⟨toLegacySingle hX hs hu, fromLegacySingle hX hs hu,
    fun a ↦ singleFor_eq_of_disc hX _ _ rfl, fun a ↦ by
      apply TopUnary.string_eq_of_disc_duration
      · funext j
        change Fin 1 at j
        rw [Fin.eq_zero j]
        rfl
      · exact funext fun j ↦ j.elim0⟩

theorem singleOfFlagsEquiv_class {i z : Fin 4} (a : SingleFor X i z) :
    (singleOfFlagsEquiv hX hs hu i z a).relClass = a.disc.relClass := by
  change (∑ _ : Fin 1, a.disc.relClass) = a.disc.relClass
  rw [Fin.sum_univ_one]

private def legacyMaslovTwoEquiv {i z : Fin 4} (h : i.val = z.val + 1) :
    {a : RoundUnary.String i z 0 // trineRelativeMaslov a.relClass = 2} ≃ RigidFibre i z :=
  Equiv.ofBijective (fun a ↦ ⟨0, a.val, by
    rw [RoundUnary.String.expectedDimension_eq, a.property]
    have hcast : (i.val : ℤ) = (z.val : ℤ) + 1 := by exact_mod_cast h
    linarith only [hcast]⟩) ⟨by
      intro a b he
      have hd := eq_of_heq (Sigma.ext_iff.mp he).2
      have hab : a.val = b.val := congrArg
        (fun c : {u : RoundUnary.String i z 0 // u.expectedDimension = 0} ↦ c.val) hd
      exact Subtype.ext hab, by
    rintro ⟨n, a, ha⟩
    have hμ : trineRelativeMaslov a.relClass = 2 := by
      rw [RoundUnary.String.expectedDimension_eq] at ha
      have hcast : (i.val : ℤ) = (z.val : ℤ) + 1 := by exact_mod_cast h
      linarith only [ha, hcast]
    have hn := a.internal_count_eq_zero hμ
    subst n
    exact ⟨⟨a, hμ⟩, rfl⟩⟩

/-- All three checked positive Maslov-two slots transfer to a field
once its actual flags have been verified. -/
def maslovTwoOfFlagsEquiv (i z : Fin 4) (h : i.val = z.val + 1) :
    {a : SingleFor X i z // trineRelativeMaslov a.disc.relClass = 2} ≃ RigidFibre i z :=
  ((singleOfFlagsEquiv hX hs hu i z).subtypeEquiv (fun a ↦ by
    rw [singleOfFlagsEquiv_class])).trans (legacyMaslovTwoEquiv h)

theorem maslovTwoOfFlagsEquiv_class {i z : Fin 4} (h : i.val = z.val + 1)
    (a : {a : SingleFor X i z // trineRelativeMaslov a.disc.relClass = 2}) :
    (maslovTwoOfFlagsEquiv hX hs hu i z h a).2.val.relClass = a.val.disc.relClass := by
  exact singleOfFlagsEquiv_class hX hs hu a.val

end

end JainFirst.PaperFaithful.Pearl2.RoundUnary
