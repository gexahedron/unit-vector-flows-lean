module

public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredCuts
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.NativeInterface.Coherence

/-! The normalized prepared patches cover the actual positive parent,
with the same thin overlaps and the same raw centered source cuts. -/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) (R : T.AffineBodyRadii hT)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "compress" => T.affineBodyCompressedParametersWith hT R

/-- The centered cut family at the actual compressed physical parameter. -/
def affineBodyCenteredCutFamilyWith (p : Param) (hp : SewingPositive p) :
    let q := compress p
    let U := T.withComponentDomains (T.bodyDomains hT q.2)
    let hU := withComponentDomains_valid hT (T.bodyDomains hT q.2)
    AffineCutFamily (U.affineContract hU q
      (fun e ↦ ((T.affineBodyCompressedParametersWith_positive hT R p hp) e).le)) := by
  let q := compress p
  let U := T.withComponentDomains (T.bodyDomains hT q.2)
  let hU := withComponentDomains_valid hT (T.bodyDomains hT q.2)
  let radii := R q.2
  have hq := T.affineBodyCompressedParametersWith_positive hT R p hp
  have hB (e : Fin T.edges) :
      U.edgeDilation hU q.1 e * (radii e.succ).output < U.affineEdgeOuterRadius hU radii e := by
    exact T.affineBodyCompressedParametersWith_inner_lt_outer_actual hT R p hp e
  exact U.affineCenteredCutFamily hU radii q hq hB

theorem affineNormalizedCenteredSewingPatchWith_positive_region (p : Param) (hp : SewingPositive p)
    (v : Fin (T.edges+1)) :
    {z | (p,z) ∈ (T.affineNormalizedCenteredSewingPatchWith hT R v).region} =
      (T.affineBodyCenteredCutFamilyWith hT R p hp).region v := by
  let q := compress p
  let U := T.withComponentDomains (T.bodyDomains hT q.2)
  let hU := withComponentDomains_valid hT (T.bodyDomains hT q.2)
  let radii := R q.2
  have hq := T.affineBodyCompressedParametersWith_positive hT R p hp
  have hB (e : Fin T.edges) :
      U.edgeDilation hU q.1 e * (radii e.succ).output < U.affineEdgeOuterRadius hU radii e := by
    exact T.affineBodyCompressedParametersWith_inner_lt_outer_actual hT R p hp e
  ext z
  change (q,z) ∈ T.normalizedCenteredPhysicalRegion hT R v ↔
    z ∈ (U.affineCenteredCutFamily hU radii q hq hB).region v
  exact T.normalizedCenteredPhysicalRegion_positive hT R v q hq hB z

/-- The prepared atlas and the simultaneous positive centered gluing have
one common parent, and the gauge images exhaust its punctured surface. -/
theorem affineNormalizedCenteredSewingPatchWith_positive_cover (p : Param) (hp : SewingPositive p) :
    (⋃ v, (T.affineNormalizedCenteredSewingPatchWith hT R v).embed p ''
      {z | (p,z) ∈ (T.affineNormalizedCenteredSewingPatchWith hT R v).region}) =
      ((T.affineNormalizedCenteredSewingPatchWith hT R 0).parentDomain p).surface := by
  let q := compress p
  have hq := T.affineBodyCompressedParametersWith_positive hT R p hp
  let U := T.withComponentDomains (T.bodyDomains hT q.2)
  let hU := withComponentDomains_valid hT (T.bodyDomains hT q.2)
  let A := U.affineContract hU q (fun e ↦ (hq e).le)
  let C := T.affineBodyCenteredCutFamilyWith hT R p hp
  let D := T.affineBodyPositiveDomain hT q hq
  let N := stableNormalizer (T.sewnArity_stable hT) D
  let NDom := stableNormalizedDomain (T.sewnArity_stable hT) D
  have hPFibre : (A.contraction.tree.domain 0).surface = D.surface := by
    have har := (affineContract_positive_root_arity U hU q hq).trans (withComponentDomains_sewnArity T _)
    have hEq := (affineParentDomain_heq U hU q hq).trans (affineBodyPositiveDomain_heq T hT q hq)
    exact TwoEdgeCorner.surface_eq_of_heq_domains har hEq
  have hC : (⋃ v, (A.gauge v).toFun '' (C.region v)) = D.surface := by
    ext y
    constructor
    · intro hy
      obtain ⟨v,z,hz,rfl⟩ := mem_iUnion.mp hy
      have hV : A.contraction.vertex v = 0 :=
        affinePositiveVertex_eq_zero U hU q hq (A.contraction.vertex v)
      have hSurface : (A.contraction.tree.domain (A.contraction.vertex v)).surface = D.surface :=
        (congrArg (fun w ↦ (A.contraction.tree.domain w).surface) hV).trans hPFibre
      exact hSurface ▸ C.mapsTo v hz
    · intro hy
      have hY : y ∈ (A.contraction.tree.domain 0).surface := by rwa [hPFibre]
      obtain ⟨v,_,z,hz,hEq⟩ := C.covers 0 y hY
      exact mem_iUnion.mpr ⟨v,z,hz,hEq⟩
  have hIm (v : Fin (T.edges+1)) :
      (T.affineNormalizedCenteredSewingPatchWith hT R v).embed p ''
        {z | (p,z) ∈ (T.affineNormalizedCenteredSewingPatchWith hT R v).region} =
      N.toFun '' ((A.gauge v).toFun '' (C.region v)) := by
    rw [image_image, ← T.affineNormalizedCenteredSewingPatchWith_positive_region hT R p hp]
    exact (T.affineNormalizedCenteredSewingPatchWith_eq_actual hT R v p hp).image_eq
  simp only [hIm, ← image_iUnion]
  refine (congrArg (fun S : Set ℂ ↦ N.toFun '' S) hC).trans ?_
  have hParent : (T.affineNormalizedCenteredSewingPatchWith hT R 0).parentDomain p = NDom.val :=
    (T.affineNormalizedCenteredSewingPatchWith_parent hT R 0 p).trans
      (congrArg Subtype.val (affineNormalizedBodyParent_positive T hT q hq))
  refine Eq.trans ?_ (congrArg PolygonDomain.surface hParent).symm
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact D.mapsTo_surface_of_punctures N (stableNormalizer_puncture _ D) hx
  · intro hy
    have hx := NDom.val.mapsTo_surface_of_punctures N.symm (stableNormalizer_inv_puncture _ D) hy
    exact ⟨N.invFun y,hx,N.inverse.2 hy.1⟩

end JainFirst.NativeInterface.V2.DomainTree
