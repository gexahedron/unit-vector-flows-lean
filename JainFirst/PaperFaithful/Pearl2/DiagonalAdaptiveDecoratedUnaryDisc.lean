module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveDecoratedUnarySource
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveDecoratedUnarySource
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.Floer.Disc

/-! On actual Maslov-two diagonal discs the interior decoration is forced.
The forgetful map is an exact equivalence of the physical source quotients. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2850000
set_option maxRecDepth 1700

/-- The interior point is the unique actual intersection with the
diagonal selected by the integral class. -/
structure DecoratedUnaryDisc (i : Fin 3) where
  disc : MarkedDisc (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)
  center : Complex.UnitDisc
  incidence : (center : ℂ) ∈ disc.map.val.triangleDiagonalPoints i

namespace DecoratedUnaryDisc

variable {i : Fin 3}

def source (u : DecoratedUnaryDisc i) : DecoratedUnarySource :=
  ⟨u.center, u.disc.mark 0, u.disc.mark 1, fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (u.disc.mark.injective h)⟩

private theorem center_unique (u : DecoratedUnaryDisc i) {a : ℂ}
    (ha : a ∈ u.disc.map.val.triangleDiagonalPoints i) : a = u.center := by
  obtain ⟨q, _, hq⟩ := triangle_basis_unique_collision u.disc.map u.disc.class_eq
  have hc := u.incidence
  rw [hq, mem_singleton_iff] at ha hc
  exact ha.trans hc.symm

/-- Every original physical automorphism already carries the unique
diagonal decoration to the same decoration on the other representative. -/
theorem transport_center (u v : DecoratedUnaryDisc i) (f : DiscAutomorphism)
    (h : EqOn u.disc.map.val (v.disc.map.val ∘ f.toFun) closedDisc) :
    f.toFun u.center = v.center := by
  apply v.center_unique
  refine ⟨f.interior u.incidence.1, ?_⟩
  have he := congrArg (trineDiagonalProjection i) (h (ball_subset_closedBall u.incidence.1))
  exact (congrArg Prod.fst he).symm.trans (u.incidence.2.trans (congrArg Prod.snd he))

def setoid (i : Fin 3) : Setoid (DecoratedUnaryDisc i) :=
  (MarkedDisc.reparametrization (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)).comap
    DecoratedUnaryDisc.disc

theorem setoid_iff (u v : DecoratedUnaryDisc i) :
    setoid i u v ↔ ∃ f : DiscAutomorphism,
      EqOn u.disc.map.val (v.disc.map.val ∘ f.toFun) closedDisc ∧
      (∀ m, f.toFun (u.disc.mark m) = v.disc.mark m) ∧ f.toFun u.center = v.center := by
  change u.disc.Reparametrized v.disc ↔ _
  constructor
  · rintro ⟨f, h, hm⟩
    exact ⟨f, h, hm, transport_center u v f h⟩
  · rintro ⟨f, h, hm, _⟩
    exact ⟨f, h, hm⟩

private theorem forget_bijective (i : Fin 3) :
    Bijective (Quotient.map DecoratedUnaryDisc.disc
      (fun _ _ h ↦ h) : Quotient (setoid i) →
        DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro u v h
    have he : (Quotient.mk _ u.disc : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)) =
        Quotient.mk _ v.disc := h
    have hr : u.disc.Reparametrized v.disc := Quotient.exact he
    exact Quotient.sound (show setoid i u v from hr)
  · intro d
    obtain ⟨u, rfl⟩ := Quotient.exists_rep d
    obtain ⟨q, hq, hC⟩ := triangle_basis_unique_collision u.map u.class_eq
    let v : DecoratedUnaryDisc i := ⟨u, Complex.UnitDisc.mk q (mem_ball_zero_iff.1 hq),
      hC.symm ▸ mem_singleton q⟩
    exact ⟨Quotient.mk _ v, rfl⟩

/-- Forgetting the forced interior decoration from a physical classwise
quotient retains every map and both exterior marks. -/
def forgetEquiv (i : Fin 3) :
    Quotient (setoid i) ≃ DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i) :=
  Equiv.ofBijective (Quotient.map DecoratedUnaryDisc.disc (fun _ _ h ↦ h)) (forget_bijective i)

theorem forgetEquiv_mk (u : DecoratedUnaryDisc i) :
    forgetEquiv i (Quotient.mk _ u) = Quotient.mk _ u.disc := by
  rw [forgetEquiv]
  rfl

/-- The normalized second mark read from the original physical quotient
is exactly the coordinate of its forced decorated source. -/
theorem normalizedSecond_eq (u : DecoratedUnaryDisc i) :
    let d : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i) := Quotient.mk _ u.disc
    triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 d) ⟨d, rfl⟩ = u.source.normalizedSecond := by
  intro d
  let q := DiscModuli.eval 0 d
  obtain ⟨w, hw⟩ := triangleTwoMarkedOrbit_surjective i q (⟨d, rfl⟩ : TriangleTwoMarkedFibre i q)
  rw [← hw, triangleTwoMarkedFibreEquiv_orbit]
  let v : DecoratedUnaryDisc i :=
    ⟨triangleTwoMarkedDisc i q w, Complex.UnitDisc.mk 0 (by simp),
      (triangleNormalizedDisc_normalized i q).2.symm ▸ mem_singleton 0⟩
  have he : u.disc.Reparametrized v.disc := Quotient.exact (congrArg Subtype.val hw).symm
  obtain ⟨f, hf, hMark⟩ := he
  have h0 : f.toFun u.source.center = 0 := transport_center u v f hf
  have h1 : f.toFun u.source.first = 1 :=
    (hMark 0).trans FirstUnaryMorseBoundary.firstMark_value
  have hF := DiscAutomorphism.eqOn_of_same_normalization f u.source.normalizingAut
    u.source.center u.source.first h0 u.source.center_normalized h1 u.source.first_normalized
  apply Subtype.ext
  apply Subtype.ext
  change (w.val : ℂ) = u.source.normalizingAut.toFun u.source.second
  exact (hMark 1).symm.trans (hF (sphere_subset_closedBall u.source.second.property))

end DecoratedUnaryDisc

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
