module

public import JainFirst.NativeInterface.V2.AffineHarmonicThinLocations
public import JainFirst.Floer.AffineStructurePlateaus
public import JainFirst.Floer.AffineHamiltonianPlateaus
import all JainFirst.NativeInterface.V2.AffineHarmonicThinLocations
import all JainFirst.NativeInterface.V2.AffineNormalizedGaugeAnchors
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineSubtreeIntervalLabels
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.Floer.AffineTreeNeckCoordinate
import all JainFirst.Floer.AffineTreeNeckHamiltonian
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineRecoveryIntervals
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.Floer.AffineStructurePlateaus
import all JainFirst.Floer.AffineHamiltonianPlateaus
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.Coherence

/-! Both source sides of a literal thin neck pull back the same
normalized parent pair Hamiltonian and compatible structure. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

/-- The neck time is carried by every automorphism taking the chosen
output and input to the corresponding output and input. -/
theorem MarkedAffineSplice.affineNeckTime_of_marked {n m : ℕ}
    (d : Domain n) (D : Domain m) (i : Fin n) (j : Fin m) (G : DiscAutomorphism)
    (h0 : G.toFun (d.puncture 0) = D.puncture 0)
    (h1 : G.toFun (d.puncture i.succ) = D.puncture j.succ) {z : ℂ} (hz : z ∈ d.surface) :
    affineNeckTime D j (G.toFun z) = affineNeckTime d i z := by
  have hMarks (k : Fin 2) :
      G.toFun ((affineNeckDomain d i).puncture k) = (affineNeckDomain D j).puncture k := by
    fin_cases k
    · change G.toFun ((affineNeckDomain d i).puncture 0) = (affineNeckDomain D j).puncture 0
      simpa only [affineNeckDomain_output] using h0
    · change G.toFun ((affineNeckDomain d i).puncture 1) = (affineNeckDomain D j).puncture 1
      simpa only [affineNeckDomain_input] using h1
  exact UnaryStrip.unaryTime_automorphism _ _ G hMarks (surface_subset_affineNeck d i hz)

namespace DomainTree

variable {O : Type} (T : DomainTree O) (hT : T.Valid)
  (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)

local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "q" => T.affineHarmonicBodyCompressedParameters hT p
local notation "hq" => T.affineBodyCompressedParametersWith_positive hT R p hp
local notation "d" => T.bodyDomains hT (Prod.snd q)
local notation "U" => (T.withComponentDomains d)
local notation "hU" => withComponentDomains_valid hT d
local notation "hn" => (fun e ↦ le_of_lt (hq e))
local notation "A" => affineContract U hU q hn
local notation "D" => Subtype.val (T.affineNormalizedBodyParent hT q)
local notation "N" => stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT q hq)
local notation "C" => T.affineNormalizedCenteredSewingPatch hT
local notation "L" => T.affineNormalizedHarmonicCollar hT p hp
local notation "G" => (fun v ↦ T.affineNormalizedBodyGauge hT v q hq)

include hp in
private theorem surface_of_patch_region (v : Fin (T.edges+1)) {z : ℂ}
    (hz : (p,z) ∈ (C v).region) : z ∈ (d v).surface := by
  have h := (T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT R v p hp).2.2.1 hz
  rw [affineBodyCompressedParametersWith_body T hT R p]
  exact h

set_option maxHeartbeats 1700000 in
theorem affineNormalizedHarmonicCollar_source_inputCap (e : Fin T.edges) {z : ℂ}
    (hz : (p,z) ∈ (C (T.parent e)).region)
    (hc : (L e).contains ((C (T.parent e)).embed p z)) :
    ‖outputHalfPlaneCoordinate (d (T.parent e)) z -
      (finiteCoordinate (d (T.parent e)) (T.slot e) : ℂ)‖ ≤ (R q.2 (T.parent e)).input (T.slot e) := by
  let v := T.parent e
  have hY : (C v).embed p z ∈ (D).surface :=
    (T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT R v p hp).2.2.2 hz
  have hOuter := ((T.affineNormalizedHarmonicCollar_contains_iff hT p hp e hY).mp hc).1.2
  have hInv : ((A).gauge v).invFun ((N).invFun ((C v).embed p z)) = z :=
    (congrArg ((A).gauge v).invFun (T.affineNormalizedCenteredSewingPatch_raw_inverse hT p hp v hz)).trans
      (((A).gauge v).inverse.1 (T.surface_of_patch_region hT p hp v hz).1)
  change ‖outputHalfPlaneCoordinate (d v) (((A).gauge v).invFun ((N).invFun ((C v).embed p z))) -
    (finiteCoordinate (d v) (T.slot e) : ℂ)‖ < (R q.2 v).input (T.slot e) at hOuter
  rw [hInv] at hOuter
  exact hOuter.le

set_option maxHeartbeats 2000000 in
theorem affineNormalizedHarmonicCollar_source_outputExterior (e : Fin T.edges) {z : ℂ}
    (hz : (p,z) ∈ (C e.succ).region) (hc : (L e).contains ((C e.succ).embed p z)) :
    (R q.2 e.succ).output ≤ ‖outputHalfPlaneCoordinate (d e.succ) z -
      (affineOutputAnchor (d e.succ) ((by decide : 1 ≤ 2).trans (hT.1 e.succ)) : ℂ)‖ := by
  let v := e.succ
  let y := (N).invFun ((C v).embed p z)
  have hY : (C v).embed p z ∈ (D).surface :=
    (T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT R v p hp).2.2.2 hz
  obtain ⟨hO,hI⟩ := (T.affineNormalizedHarmonicCollar_contains_iff hT p hp e hY).mp hc
  have hDist : (U).edgeDilation hU q.1 e * (R q.2 v).output <
      (U).affineCenteredNodeDistance hU q hn e y :=
    lt_of_not_ge (fun h ↦ hI ⟨hO.1,h⟩)
  have hS : y ∈ ((A).contraction.tree.domain ((A).contraction.vertex v)).surface := by
    rw [(U).fibreSurface_eq_positiveSurface hU q hq v]
    exact hO.1
  have hNeck := (U).affineContract_neckCoordinate_on_fibre hU q hn e (hq e) y hS
  change (U).affineCenteredNodeDistance hU q hn e y = _ at hNeck
  rw [hNeck] at hDist
  have hInv : ((A).gauge v).invFun y = z :=
    (congrArg ((A).gauge v).invFun (T.affineNormalizedCenteredSewingPatch_raw_inverse hT p hp v hz)).trans
      (((A).gauge v).inverse.1 (T.surface_of_patch_region hT p hp v hz).1)
  have hb := (lt_of_mul_lt_mul_left hDist (edgeDilation_pos (U) hU q.1 hn e (hq e)).le).le
  have hInv' : ((A).gauge e.succ).invFun y = z := hInv
  have hAnchor : finiteCoordinate ((U).domain e.succ) ((U).affineFirstInput hU e.succ) =
      affineOutputAnchor (d e.succ) ((by decide : 1 ≤ 2).trans (hT.1 e.succ)) := by
    unfold affineOutputAnchor affineFirstInput
    rfl
  rw [hInv',hAnchor] at hb
  exact hb

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  (P : O × O → StripData form) (S : ∀ v : Fin (T.edges+1), PolygonData
    (T.bodyDomains hT ((T.affineHarmonicBodyCompressedParameters hT p).2) v) form)

local notation "X" => T.affineParentLabels hT T.bodyCount

private theorem normalizedHarmonicCollar_profile (e : Fin T.edges) (v : Fin (T.edges+1))
    (i : Fin (T.arity v)) {z : ℂ} (hz : (p,z) ∈ (C v).region)
    (hMark : T.recoveryFlagIndex hT ⟨v,i⟩ = (L e).first)
    (hForm : ∀ x, (S v).hamiltonianForm z x =
      affineNeckCovector (P ((L e).orderedLabels X)).hamiltonian (d v) i z x)
    (hComplex : (S v).complexStructure z = (P ((L e).orderedLabels X)).complexStructure.freezeSmooth
      (affineNeckTime (d v) i z)) :
    (∀ x, (affineNeckCovector (P ((L e).orderedLabels X)).hamiltonian D (L e).first
      ((C v).embed p z) x).comp (fderivWithin ℝ (G v).toFun closedDisc z) = (S v).hamiltonianForm z x) ∧
    (S v).complexStructure z = (P ((L e).orderedLabels X)).complexStructure.freezeSmooth
      (affineNeckTime D (L e).first ((C v).embed p z)) := by
  have hzS := T.surface_of_patch_region hT p hp v hz
  have h0 := T.affineNormalizedBodyGauge_output hT v q hq
  have h1 := T.affineNormalizedBodyGauge_input hT v i q hq
  rw [hMark] at h1
  have hY := T.affineNormalizedCenteredSewingPatchWith_eq_actual hT R v p hp hz
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [hY,hForm x]
    exact affineNeckCovector_pullback_of_marked _ (d v) D i (L e).first (G v) h0 h1 hzS x
  · rw [hY,hComplex,affineNeckTime_of_marked (d v) D i (L e).first (G v) h0 h1 hzS]

set_option maxHeartbeats 2600000 in
/-- At a literal thin point, the selected component Hamiltonian and
structure must agree with the common normalized neck prescription. -/
theorem affineNormalizedHarmonicThin_profile
    (hK : ∀ v : Fin (T.edges+1), (R q.2 v).HamiltonianPlateaus (S v) (P ∘ T.punctureLabels v))
    (hJ : ∀ v : Fin (T.edges+1), (R q.2 v).StructurePlateaus (S v) (P ∘ T.punctureLabels v))
    (v : Fin (T.edges+1)) {z : ℂ}
    (hz : (p,z) ∈ (C v).thin) :
    ∃ e : Fin T.edges, (L e).contains ((C v).embed p z) ∧
      (∀ x, (affineNeckCovector (P ((L e).orderedLabels X)).hamiltonian D (L e).first
        ((C v).embed p z) x).comp (fderivWithin ℝ (G v).toFun closedDisc z) = (S v).hamiltonianForm z x) ∧
      (S v).complexStructure z = (P ((L e).orderedLabels X)).complexStructure.freezeSmooth
        (affineNeckTime D (L e).first ((C v).embed p z)) := by
  have hRegion : (p,z) ∈ (C v).region := hz.1
  obtain ⟨e,hv,hL⟩ := T.exists_affineNormalizedHarmonicThinNeck hT p hp v hz
  refine ⟨e,hL,?_⟩
  have hLabel := T.affineNormalizedHarmonicCollar_orderedLabels hT p hp e
  rcases hv with he | he
  · subst v
    let i := T.slot e
    have hMark : T.recoveryFlagIndex hT ⟨T.parent e,i⟩ = (L e).first :=
      (T.recoveryFlagIndex_nodalInput hT e).trans (T.affineNormalizedHarmonicCollar_first hT p hp e).symm
    have hPair : T.punctureLabels (T.parent e) i.succ = (L e).orderedLabels X :=
      (nodalInput_labels hT e).trans hLabel.symm
    have hzS := T.surface_of_patch_region hT p hp (T.parent e) hRegion
    have hCap := T.affineNormalizedHarmonicCollar_source_inputCap hT p hp e hRegion hL
    apply T.normalizedHarmonicCollar_profile hT p hp P S e (T.parent e) i hRegion hMark
    · intro x
      simpa only [Function.comp_apply,hPair,withComponentDomains] using (hK (T.parent e)).input i hzS hCap x
    · simpa only [Function.comp_apply,hPair,withComponentDomains] using (hJ (T.parent e)).input i hzS hCap
  · subst v
    let i := T.affineFirstInput hT e.succ
    have hMark : T.recoveryFlagIndex hT ⟨e.succ,i⟩ = (L e).first := by
      calc
        _ = T.recoveryFirstIndex hT e.succ := rfl
        _ = _ := (T.affineNormalizedHarmonicCollar_first hT p hp e).symm
    have hPair : T.punctureLabels e.succ 0 = (L e).orderedLabels X := hLabel.symm
    have hzS := T.surface_of_patch_region hT p hp e.succ hRegion
    have hExt := T.affineNormalizedHarmonicCollar_source_outputExterior hT p hp e hRegion hL
    apply T.normalizedHarmonicCollar_profile hT p hp P S e e.succ i hRegion hMark
    · intro x
      simpa only [Function.comp_apply,hPair,withComponentDomains,i,affineFirstInput] using (hK e.succ).output hzS hExt x
    · simpa only [Function.comp_apply,hPair,withComponentDomains,i,affineFirstInput] using (hJ e.succ).output hzS hExt

end DomainTree

end JainFirst.NativeInterface.V2
