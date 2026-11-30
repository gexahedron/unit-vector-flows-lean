module

public import JainFirst.NativeInterface.V2.AffineHarmonicNormalizedCollars
public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineHarmonicNormalizedCollars
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredCover
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineCenteredTreeRegions
import all JainFirst.NativeInterface.Coherence

/-! The literal thin locus of the selected harmonic atlas has the
centered annulus and ordered label pair of an actual incident edge. -/

public noncomputable section

open Function Set

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

/-- The ordered sides enclosing the collar's complete interval of marks. -/
def NormalizedThinCollar.orderedLabels {O : Type} {n : ℕ} {D : Domain n}
    (L : NormalizedThinCollar D) (X : Fin (n+1) → O) : O × O :=
  (X L.first.castSucc,X L.last.succ)

/-- Two actual collars at the same marked parent point prescribe the
same ordered pair. -/
theorem NormalizedThinCollar.matches_on_common_parent {O : Type} {n : ℕ}
    {D D' : Domain n} (hD : D = D') {X X' : Fin (n+1) → O} (hX : X = X')
    (L : NormalizedThinCollar D) (L' : NormalizedThinCollar D') {y y' : ℂ} (hy : y = y')
    (h : L.contains y) (h' : L'.contains y') :
    L.first = L'.first ∧ L.last = L'.last ∧ L.orderedLabels X = L'.orderedLabels X' := by
  subst D' X' y'
  obtain ⟨hFirst,hLast⟩ := L.endpoints_eq_of_contains L' h h'
  exact ⟨hFirst,hLast,by simp only [orderedLabels,hFirst,hLast]⟩

namespace DomainTree

variable {O : Type} (T : DomainTree O) (hT : T.Valid)
  (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)

local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "q" => T.affineHarmonicBodyCompressedParameters hT p
local notation "hq" => T.affineBodyCompressedParametersWith_positive hT R p hp
local notation "d" => T.bodyDomains hT (Prod.snd q)
local notation "U" => (T.withComponentDomains d)
local notation "hU" => withComponentDomains_valid hT d
local notation "A" => affineContract U hU q (fun e ↦ le_of_lt (hq e))
local notation "D" => Subtype.val (T.affineNormalizedBodyParent hT q)
local notation "N" => stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT q hq)
local notation "C" => T.affineNormalizedCenteredSewingPatch hT
local notation "L" => T.affineNormalizedHarmonicCollar hT p hp

/-- The labels read on the normalized interval are exactly those of
the two sides at the incident input and output. -/
theorem affineNormalizedHarmonicCollar_orderedLabels (e : Fin T.edges) :
    (L e).orderedLabels (T.affineParentLabels hT T.bodyCount) = T.outputLabels e.succ := by
  unfold NormalizedThinCollar.orderedLabels
  rw [T.affineNormalizedHarmonicCollar_first hT p hp e,T.affineNormalizedHarmonicCollar_last hT p hp e]
  exact T.affineParentLabels_childInterval_pair hT T.bodyCount e

/-- The actual chart embedding is the raw affine gauge followed by
the one common stable normalizer. -/
theorem affineNormalizedCenteredSewingPatch_raw_inverse (v : Fin (T.edges+1)) {z : ℂ}
    (hz : (p,z) ∈ (C v).region) :
    (N).invFun ((C v).embed p z) = ((A).gauge v).toFun z := by
  have hs := (T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT R v p hp).2.2.1 hz
  have ha := T.affineNormalizedCenteredSewingPatchWith_eq_actual hT R v p hp hz
  change (C v).embed p z = (N).toFun (((A).gauge v).toFun z) at ha
  exact (congrArg (N).invFun ha).trans ((N).inverse.1 (((A).gauge v).mapsTo_closed hs.1))

set_option maxHeartbeats 1800000 in
private theorem raw_mem_affineCenteredImageRegion (v : Fin (T.edges+1)) {z : ℂ}
    (hz : (p,z) ∈ (C v).region) :
    (N).invFun ((C v).embed p z) ∈ (U).affineCenteredImageRegion hU (R q.2) q hq v := by
  let B := T.affineBodyCenteredCutFamilyWith hT R p hp
  have hB : ∀ e, (U).edgeDilation hU q.1 e * (R q.2 e.succ).output <
      (U).affineEdgeOuterRadius hU (R q.2) e :=
    T.affineBodyCompressedParametersWith_inner_lt_outer_actual hT R p hp
  have haz := T.affineNormalizedCenteredSewingPatch_raw_inverse hT p hp v hz
  have hzB : z ∈ B.region v :=
    (T.affineNormalizedCenteredSewingPatchWith_positive_region hT R p hp v) ▸ hz
  have hIm : (N).invFun ((C v).embed p z) ∈ B.image v := ⟨z,hzB,haz.symm⟩
  exact ((U).affineCenteredCutFamily_image_eq hU (R q.2) q hq hB v) ▸ hIm

set_option maxHeartbeats 2200000 in
/-- A point in a literal positive thin locus lies in the normalized
annulus of an actual edge incident to its source component. -/
theorem exists_affineNormalizedHarmonicThinNeck (v : Fin (T.edges+1)) {z : ℂ}
    (hz : (p,z) ∈ (C v).thin) :
    ∃ e : Fin T.edges, (v = T.parent e ∨ v = e.succ) ∧ (L e).contains ((C v).embed p z) := by
  have hv : (p,z) ∈ (C v).region := hz.1
  obtain ⟨w,hwv,wz,hw,hEq⟩ := hz.2.2
  have hw' : (p,wz) ∈ (C w).region := hw
  change (C w).embed p wz = (C v).embed p z at hEq
  have hY : (C v).embed p z ∈ (D).surface :=
    (T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT R v p hp).2.2.2 hv
  have hvY := T.raw_mem_affineCenteredImageRegion hT p hp v hv
  have hwY := T.raw_mem_affineCenteredImageRegion hT p hp w hw'
  rw [hEq] at hwY
  have hB : ∀ e, (U).edgeDilation hU q.1 e * (R q.2 e.succ).output <
      (U).affineEdgeOuterRadius hU (R q.2) e :=
    T.affineBodyCompressedParametersWith_inner_lt_outer_actual hT R p hp
  rcases (U).affineCenteredImageRegion_overlap_adjacent hU (R q.2) q hq hB hwv.symm hvY hwY with
    ⟨e,hev,hew⟩ | ⟨e,hew,hev⟩
  · refine ⟨e,Or.inl hev.symm,(T.affineNormalizedHarmonicCollar_contains_iff hT p hp e hY).2 ⟨?_,?_⟩⟩
    · have hOuter := hwY.2.1
      rw [← hew,incomingCollar_succ] at hOuter
      exact hOuter
    · exact hvY.2.2 e hev
  · refine ⟨e,Or.inr hev.symm,(T.affineNormalizedHarmonicCollar_contains_iff hT p hp e hY).2 ⟨?_,?_⟩⟩
    · have hSet : (U).incomingCollar ((U).affineCenteredOuterCollar hU (R q.2) q hq) v =
          (U).affineCenteredOuterCollar hU (R q.2) q hq e := by
        rw [← hev,incomingCollar_succ]
      exact hSet ▸ hvY.2.1
    · exact hwY.2.2 e hew

end DomainTree

/-- The collar witness is available for any member of the literal shared
harmonic atlas with its actual normalized parent. -/
theorem affineNormalizedCenteredAtlas_exists_thinCollar {O : Type} :
    ∀ q b n m (C : SewingPatch O q b n m), C ∈ affineNormalizedCenteredAtlas O q b n m →
      ∀ p z, (p,z) ∈ C.thin →
        ∃ L : NormalizedThinCollar (C.parentDomain p), L.contains (C.embed p z) := by
  apply affineNormalizedCenteredAtlas_forall
  intro T hT v p z hz
  have hp : SewingPositive p := hz.2.1
  obtain ⟨e,_,he⟩ := T.exists_affineNormalizedHarmonicThinNeck hT p hp v hz
  exact ⟨T.affineNormalizedHarmonicCollar hT p hp e,he⟩

end JainFirst.NativeInterface.V2
