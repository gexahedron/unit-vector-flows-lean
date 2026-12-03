module

public import JainFirst.Floer.RoundDiscProductEquatorRealChart
public import JainFirst.Floer.RoundTrineDiscOffShellChart
public import JainFirst.Floer.RoundTrineDiscMarkedReturnQuotient
public import JainFirst.Floer.RoundTrineDiscAmbientMarkedQuotient
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.RoundTrineDiscMarkedReturnQuotient
import all JainFirst.Floer.RoundTrineDiscAmbientMarkedQuotient
import all JainFirst.Floer.RoundDiscProductEquatorRealChart
import all JainFirst.Floer.Triangle
import all JainFirst.J0DiscStabilizer

/-! The exact normalized marked quotient chart of a moving round trine disc
with a literal constant round equator factor. -/

public noncomputable section

open CategoryTheory Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 105000

local notation "V" => TrineComplexCoordinates
local notation "Jₑ" => TiltedTorus.sphereStructure
local notation "Jₚ" => discProductStructure triangleProductStructure Jₑ
local notation "Β(" i "," a ")" => roundDiscProductConstantClass (roundDiscSphereEquatorPoint a) (trineDiagonalBasis i)

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

private local instance roundTrineEquatorMarkedTopology (i : Fin 3) :
    TopologicalSpace (DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)) :=
  discModuliTopology (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

set_option maxHeartbeats 4700000 in
/-- The state space uses the actual physical trine slice zeros, together
with the real coordinate of the constant factor, and maps into an open
germ of the original geometric quotient. Every point writes the literal
same normalized mark and the exact physical product map on the whole disc. -/
theorem exists_roundTrineDiscEquatorMarkedChart (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (a : Circle) :
    ∃ (d : RoundTrineDiscOffShellChart hq i g),
      let Z := {x : (roundTrineDiscAmbientSlice hq i).ker // roundTrineDiscAmbientResidual hq i d.e x.val = 0}
      ∃ (C : OpenPartialHomeomorph (Z × ℝ) (DiscModuli Jₚ 1 Β(i,a))),
        ((⟨0, d.residual_zero⟩, 0) : Z × ℝ) ∈ C.source ∧
          C (⟨0, d.residual_zero⟩, 0) = Quotient.mk _
            (roundDiscMarkedConstantProduct triangleProductStructure Jₑ (roundDiscSphereEquatorPoint a)
              (trineDiagonalBasis i) (triangleRotatedReference i g) (roundDiscSphereEquatorPoint a)) ∧
          ∀ x ∈ C.source,
            ∃ v : MarkedDisc Jₚ 1 Β(i,a),
              (v.mark 0 : ℂ) = 1 ∧ C x = Quotient.mk _ v ∧
              EqOn v.map.val.toFun
                (fun z ↦ (d.map x.1.val.val z, (roundDiscEquatorRealPoint a x.2).val)) closedDisc := by
  obtain ⟨d⟩ := exists_roundTrineDiscOffShellChart hq i g
  obtain ⟨hzero, Q, hQ₀, hQref, hQ⟩ :=
    exists_roundTrineDiscMarkedReturnQuotientChart hq i g d.e d.e_zero_mem d.e_zero d.e_flat
  obtain ⟨W, T, _, hW₀, _, hTW, hT₀, hT⟩ := exists_roundTrineDiscAmbientMarkedQuotient_of_weakChart
    hq i g d.e (roundTrineDiscAmbientResidual hq i d.e) d.residual_zero hzero d.U d.open_U
      (d.core_subset d.zero_core) d.map d.residual_zero_iff d.map_readout Q hQ₀ hQref
      (fun ξ hξ ↦ (hQ ξ hξ).2)
  let Z := {x : (roundTrineDiscAmbientSlice hq i).ker // roundTrineDiscAmbientResidual hq i d.e x.val = 0}
  let C : OpenPartialHomeomorph (Z × ℝ) (DiscModuli Jₚ 1 Β(i,a)) := roundDiscMarkedConstantOpenChart triangleProductStructure Jₑ (roundDiscSphereEquatorPoint a)
    (trineDiagonalBasis i) roundDiscSphereEquator_zeroClass_constant T (roundDiscEquatorRealChart a)
  have h₀ : (⟨0, d.residual_zero⟩ : {x : (roundTrineDiscAmbientSlice hq i).ker //
      roundTrineDiscAmbientResidual hq i d.e x.val = 0}) ∈ T.source := by
    rw [hTW]
    exact hW₀
  refine ⟨d, C, ?_, ?_, ?_⟩
  · exact ⟨⟨h₀, trivial⟩, trivial⟩
  · have h := roundDiscMarkedConstantOpenChart_apply_rep triangleProductStructure Jₑ
      (roundDiscSphereEquatorPoint a) (trineDiagonalBasis i) roundDiscSphereEquator_zeroClass_constant
      T (roundDiscEquatorRealChart a) ⟨0, d.residual_zero⟩ 0 (triangleRotatedReference i g) hT₀
    rw [roundDiscEquatorRealChart_zero] at h
    exact h
  · intro x hx
    have hx₀ : x.1 ∈ T.source := hx.1.1
    obtain ⟨u, hmark, hread, hquot⟩ := hT x.1 hx₀
    let v : MarkedDisc Jₚ 1 Β(i,a) := roundDiscMarkedConstantProduct triangleProductStructure Jₑ (roundDiscSphereEquatorPoint a)
      (trineDiagonalBasis i) u (roundDiscEquatorRealPoint a x.2)
    refine ⟨v, hmark, ?_, fun z hz ↦ Prod.ext (hread hz) rfl⟩
    exact roundDiscMarkedConstantOpenChart_apply_rep triangleProductStructure Jₑ
      (roundDiscSphereEquatorPoint a) (trineDiagonalBasis i) roundDiscSphereEquator_zeroClass_constant
      T (roundDiscEquatorRealChart a) x.1 x.2 u hquot

/-- The actual source action on a trine-class product disc has no stabilizer
on the complete closed source. The projection preserves the integral class. -/
theorem roundTrineDiscEquator_freedom (i : Fin 3) (a : Circle)
    (v : MarkedDisc Jₚ 1 Β(i,a)) (φ : DiscAutomorphism)
    (hφ : EqOn (v.map.val ∘ φ.toFun) v.map.val closedDisc) : EqOn φ.toFun id closedDisc := by
  let u := roundDiscMarkedConstantFst triangleProductStructure Jₑ (roundDiscSphereEquatorPoint a)
    (trineDiagonalBasis i) v
  obtain ⟨w, hw⟩ := eqOn_round u.map.val u.map.property
  have hwc : w.relClass = u.map.val.relClass := by
    have hp : w.pairMap = u.map.val.pairMap :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ hw (TrineHolomorphicDisc.diskComplexParameter_mem z))
    rw [TrineHolomorphicDisc.relClass, hp, Disc.relClass, complexOrientedDiskClass_eq_neg_standard, map_neg]
    rfl
  have hμ : trineRelativeMaslov w.relClass = 2 := by
    rw [hwc, u.class_eq, trineRelativeMaslov_diagonalBasis]
  apply w.eqOn_id_of_discAutomorphism hμ φ
  intro z hz
  apply riemannTrineToRound.injective
  exact ((hw (φ.mapsTo_closed hz)).trans (congrArg Prod.fst (hφ hz))).trans (hw hz).symm

end JainFirst.NativeInterface.V2
