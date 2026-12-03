module

public import JainFirst.Floer.RoundTrineDiscMarkedCentre
public import JainFirst.Floer.MinimalDiscTrineRotatedCoordinates
import all JainFirst.Floer.MinimalDiscTrineRotatedCoordinates
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
import all JainFirst.TrineIntersectionDegrees
import all JainFirst.DiscLinearizationTriangle
import all JainFirst.Floer.Triangle
import all JainFirst.J0TriangleRotations

/-!
# The measured marked contact is the actual complementary coincidence

Equality of the complementary factors is independent of the physical target
rotation. In each finite chart these are both ordinary Riemann coordinates,
so the measured contact vanishes exactly at the physical diagonal. This
identifies the linear analytic source gauge with the geometric marked gauge
used by the round classification.
-/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer
open scoped Manifold

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2500000

private def riemannComplementaryPair (i : Fin 3) (x : RiemannTrineProduct) : OnePoint ℂ × OnePoint ℂ :=
  ![(x.2.1, x.2.2), (x.2.2, x.1), (x.1, x.2.1)] i

private theorem complementaryPair_triangleCoordinates (i : Fin 3) (p : TrineProduct) :
    (riemannComplementaryPair i (triangleCoordinates p)).1 = (riemannComplementaryPair i (triangleCoordinates p)).2 ↔
      (trineDiagonalProjection i p).1 = (trineDiagonalProjection i p).2 := by
  rw [triangleCoordinates_apply]
  fin_cases i <;> exact (OnePoint.homeomorphSphere.symm.injective.eq_iff)

private theorem complementaryPair_rotation (i : Fin 3) (g : TriangleRotationGroup) (q : RiemannTrineProduct) :
    (riemannComplementaryPair i (g.val • q)).1 = (riemannComplementaryPair i (g.val • q)).2 ↔
      (riemannComplementaryPair i q).1 = (riemannComplementaryPair i q).2 := by
  fin_cases i <;> exact (MulAction.injective g.val).eq_iff

private theorem complementaryPair_affineCoordinates (i : Fin 3) (q : RiemannTrineProduct) :
    let x := (triangleFactorRotation i).symm (triangleProductChart i q)
    x.2.1 = OnePoint.affineChart (riemannComplementaryPair i q).1 ∧
      x.2.2 = OnePoint.affineChart (riemannComplementaryPair i q).2 := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

private theorem complementaryPair_affineSource (i : Fin 3) (q : RiemannTrineProduct)
    (hq : q ∈ (triangleProductChart i).source) :
    (riemannComplementaryPair i q).1 ∈ OnePoint.affineChart.source ∧
      (riemannComplementaryPair i q).2 ∈ OnePoint.affineChart.source := by
  fin_cases i
  · exact hq.2
  · exact ⟨hq.2.2, hq.1⟩
  · exact ⟨hq.1, hq.2.1⟩

/-- The measured physical affine centre contact vanishes precisely when
the actual two complementary round sphere factors coincide. -/
theorem roundTrineMarkedCentreContact_iff_intrinsicDiagonal (i : Fin 3) (g : TriangleRotationGroup)
    (p : TrineProduct) (hp : p ∈ (trineRotatedAffineChart i g).source) :
    markedCentreContact i (trineRotatedAffineChart i g p) = 0 ↔
      (trineDiagonalProjection i p).1 = (trineDiagonalProjection i p).2 := by
  let q := triangleCoordinates ((triangleProjectiveRotation g).symm p)
  have hq : q ∈ (triangleProductChart i).source := (trineRotatedAffineChart_source i g p).1 hp
  have hrs := triangleProjectiveRotation_coordinates g ((triangleProjectiveRotation g).symm p)
  rw [Diffeomorph.apply_symm_apply] at hrs
  change triangleCoordinates p = g.val • q at hrs
  have hDiag := complementaryPair_rotation i g q
  rw [← hrs] at hDiag
  have hAffine := complementaryPair_affineCoordinates i q
  have hDomains := complementaryPair_affineSource i q hq
  change markedCentreContact i (triangleProductChart i q) = 0 ↔ _
  rw [markedCentreContact, triangleShear_apply]
  change -Complex.I *
    (((triangleFactorRotation i).symm (triangleProductChart i q)).2.1 -
      ((triangleFactorRotation i).symm (triangleProductChart i q)).2.2) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (neg_ne_zero.2 Complex.I_ne_zero), sub_eq_zero, hAffine.1, hAffine.2]
  have hIff : OnePoint.affineChart (riemannComplementaryPair i q).1 =
      OnePoint.affineChart (riemannComplementaryPair i q).2 ↔
      (riemannComplementaryPair i q).1 = (riemannComplementaryPair i q).2 :=
    ⟨OnePoint.affineChart.injOn hDomains.1 hDomains.2, congrArg OnePoint.affineChart⟩
  exact hIff.trans (hDiag.symm.trans (complementaryPair_triangleCoordinates i p))

end JainFirst.PaperFaithful.Pearl2
