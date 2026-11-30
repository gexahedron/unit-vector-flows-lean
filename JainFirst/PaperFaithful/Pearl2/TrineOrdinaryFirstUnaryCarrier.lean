module

public import JainFirst.PaperFaithful.Pearl2.MorseCarriers
public import JainFirst.Floer.Triangle
import all JainFirst.Floer.Disc

/-! Raw ordinary first-entry pearls and their actual pair of marked
disc evaluations. Both entire half-line maps are retained in the quotient
comparison. The construction applies to varying target structures. -/

public noncomputable section

open Bundle Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryFirst

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

abbrev TrineField := (a : TrineLevel) → TangentSpace Iₜ a

variable (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
  {B : IntegralTrineRelativeSecondHomology}

/-- The actual marked evaluation of a parametrized ordinary disc. -/
def markedEval (u : MarkedDisc (L := triangle) J 2 B) (j : Fin 2) : TrineLevel :=
  u.map.val.eval (u.mark j)

/-- The actual parametrized one-disc configuration for an ordinary
minimum and its degree-one input under the same fixed Morse field. -/
structure Raw (X : TrineField) (p q : TrineLevel) (B : IntegralTrineRelativeSecondHomology) where
  disc : MarkedDisc (L := triangle) J 2 B
  backward : BackwardEdge X (markedEval J disc 0) p
  forward : ForwardEdge X (markedEval J disc 1) q

variable {J} {X : TrineField} {p q : TrineLevel}

/-- Quotient by actual source automorphisms, preserving marked evaluation
and hence the two pinned flow arcs. -/
@[expose] def Raw.reparametrization : Setoid (Raw J X p q B) :=
  (MarkedDisc.reparametrization (L := triangle) J 2 B).comap Raw.disc

abbrev Fibre := Quotient (Raw.reparametrization (J := J) (X := X) (p := p) (q := q) (B := B))

variable {f : TrineLevel → ℝ} (hX : IsAdaptedPseudoGradient f X)

private theorem markedEval_eq_of_reparam {a b : MarkedDisc (L := triangle) J 2 B}
    (h : a.Reparametrized b) (m : Fin 2) : markedEval J a m = markedEval J b m := by
  obtain ⟨σ, hs, hm⟩ := h
  apply Subtype.ext
  exact (hs (sphere_subset_closedBall (a.mark m).property)).trans (congrArg b.map.val (hm m))

include hX in
private theorem ray_eq {s : Set ℝ} {h₀ : 0 ∈ s} {F : Filter ℝ} {a b l : TrineLevel}
    (hab : a = b) (hs : IsPreconnected s) (v : HalfTrajectory X s h₀ F a l)
    (w : HalfTrajectory X s h₀ F b l) : v.curve = w.curve := by
  subst b
  exact congrArg HalfTrajectory.curve (HalfTrajectory.eq_of_same_node hX hs v w)

include hX in
/-- The source quotient is exactly actual conformal reparametrization of
the disc together with equality of the two physical ray maps. -/
theorem raw_reparametrization_iff (u v : Raw J X p q B) :
    Raw.reparametrization.r u v ↔ u.disc.Reparametrized v.disc ∧
      u.backward.curve = v.backward.curve ∧ u.forward.curve = v.forward.curve := by
  change u.disc.Reparametrized v.disc ↔ _
  exact ⟨fun h ↦ ⟨h, ray_eq hX (markedEval_eq_of_reparam h 0) isPreconnected_Iic u.backward v.backward,
    ray_eq hX (markedEval_eq_of_reparam h 1) isPreconnected_Ici u.forward v.forward⟩, And.left⟩

/-- The literal two-marked evaluation fibre with the actual stable cell
of the prescribed ordinary input for the same field as the rays. -/
abbrev Incidence (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (B : IntegralTrineRelativeSecondHomology) (p q : TrineLevel)
    {f : TrineLevel → ℝ} {X : TrineField} (hX : IsAdaptedPseudoGradient f X) :=
  {u : DiscModuli (L := triangle) J 2 B //
    DiscModuli.eval 0 u = p ∧ DiscModuli.eval 1 u ∈ hX.flow.stableSet q}

private def rawIncidence (hmin : hX.flow.unstableSet p = {p}) (u : Raw J X p q B) :
    Incidence J B p q hX :=
  ⟨Quotient.mk _ u.disc, by
    have h := Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto hX
      isPreconnected_Iic u.backward (Iic_mem_atBot 0))
    rw [hmin] at h
    exact mem_singleton_iff.1 h,
    Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto hX isPreconnected_Ici u.forward (Ici_mem_atTop 0))⟩

private def forgetRays (hmin : hX.flow.unstableSet p = {p}) :
    Fibre (J := J) (X := X) (p := p) (q := q) (B := B) → Incidence J B p q hX :=
  Quotient.lift (rawIncidence hX hmin) (fun _ _ h ↦ Subtype.ext (Quotient.sound h))

/-- The complete flow reconstructs both rays at actual evaluated marks.
This is a bijection on the literal source quotient for every fixed class. -/
def equivIncidence (hmin : hX.flow.unstableSet p = {p}) :
    Fibre (J := J) (X := X) (p := p) (q := q) (B := B) ≃ Incidence J B p q hX := by
  refine Equiv.ofBijective (forgetRays hX hmin) ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b fun u v h ↦ ?_
    apply Quotient.sound
    change u.disc.Reparametrized v.disc
    exact Quotient.exact (show (Quotient.mk _ u.disc : DiscModuli (L := triangle) J 2 B) =
      Quotient.mk _ v.disc from congrArg Subtype.val h)
  · intro u
    obtain ⟨d, hd⟩ := Quotient.exists_rep u.val
    have h₀ : markedEval J d 0 ∈ hX.flow.unstableSet p := by
      rw [hmin, mem_singleton_iff]
      change DiscModuli.eval 0 (Quotient.mk _ d) = p
      rw [hd]
      exact u.property.1
    have h₁ : markedEval J d 1 ∈ hX.flow.stableSet q := by
      change DiscModuli.eval 1 (Quotient.mk _ d) ∈ hX.flow.stableSet q
      rw [hd]
      exact u.property.2
    let v : Raw J X p q B :=
      ⟨d, HalfTrajectory.ofFlow hX (Iic_mem_atBot 0) (Flow.mem_unstableSet.1 h₀),
        HalfTrajectory.ofFlow hX (Ici_mem_atTop 0) (Flow.mem_stableSet.1 h₁)⟩
    exact ⟨Quotient.mk _ v, Subtype.ext hd⟩

end JainFirst.PaperFaithful.Pearl2.OrdinaryFirst
