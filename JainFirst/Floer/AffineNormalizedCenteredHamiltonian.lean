module

public import JainFirst.Floer.AffineMovingCenteredHamiltonian
public import JainFirst.Floer.AffineBodyNormalizerInverse
public import JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.Floer.AffineMovingCenteredHamiltonian
import all JainFirst.Floer.AffineBodyTransportedHamiltonian
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.NativeInterface.Coherence

/-! The additive form on the actual normalized moving affine plumbing chart. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (T : DomainTree O) (hT : T.Valid)

local notation "B" => SewingParameters T.edges T.bodyCount
local notation "U" => fun u : Fin T.bodyCount → ℝ ↦ T.withComponentDomains (T.bodyDomains hT u)
local notation "hU" => fun u : Fin T.bodyCount → ℝ ↦ withComponentDomains_valid hT (T.bodyDomains hT u)
local notation "Q" => ModelWithCorners.prod (𝓘(ℝ,B)) (ModelWithCorners.prod (𝓘(ℝ,ℂ)) I)
local notation "q" => T.affineBodyCompressedParameters hT
local notation "N" => fun p hp ↦ stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT p hp)

variable (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)

/-- Transport the same raw additive Hamiltonian to its literal marked stable normalizer. -/
def affineNormalizedBodyAdditiveHamiltonianForm (p : B) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ := by
  classical
  exact if hp : SewingPositive p then
    let f := N p hp
    (T.affineBodyAdditiveHamiltonianForm hT P J hJ p (f.invFun z) x).comp
      (fderivWithin ℝ f.invFun closedDisc z)
  else 0

def affineNormalizedBodyPositiveSurface : Set (B × ℂ) :=
  {w | SewingPositive w.1 ∧ w.2 ∈ (T.affineNormalizedBodyParent hT w.1).val.surface}

set_option maxHeartbeats 900000 in
theorem affineNormalizedBodyAdditiveHamiltonianForm_smooth (hEdges : 0 < T.edges) (w : ℂ) :
    ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : B × ℂ × M ↦ T.affineNormalizedBodyAdditiveHamiltonianForm hT P J hJ p.1 p.2.1 p.2.2 w)
      {p | (p.1,p.2.1) ∈ T.affineNormalizedBodyPositiveSurface hT} := by
  let g := T.affineBodyNormalizerInverse hT
  let F := T.affineBodyAdditiveHamiltonianForm hT P J hJ
  let S := T.affineNormalizedBodyPositiveSurface hT
  let D := T.affineBodyRawPositiveSurface hT
  have hg (p : B × ℂ) (hp : p ∈ S) : ContDiffAt ℝ ∞ g p :=
    T.affineBodyNormalizerInverse_contDiffAt hT p.1 hp.1 hp.2
  have hMap : MapsTo (fun p : B × ℂ ↦ (p.1,g p)) S D := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    have h := T.affineBodyNormalizer_inv_mem_surface hT p hp hz
    rw [T.affineBodyPositiveDomain_surface hT p hp] at h
    refine ⟨hp,?_⟩
    change g (p,z) ∈ _
    rw [show g (p,z) = (N p hp).invFun z from T.affineBodyNormalizerInverse_eq_actual hT hEdges p hp hz]
    exact h
  refine (hamiltonianForm_movingPullback_smooth F (D := D)
    (T.affineBodyAdditiveHamiltonianForm_smooth hT P J hJ) hg hMap w).congr ?_
  rintro ⟨p,z,x⟩ ⟨hp,hz⟩
  change SewingPositive p at hp
  change z ∈ (T.affineNormalizedBodyParent hT p).val.surface at hz
  rw [affineNormalizedBodyAdditiveHamiltonianForm, dite_eq_left hp, ContinuousLinearMap.comp_apply]
  have hP := (T.affineBodyNormalizerInverse_eq_actual hT hEdges p hp hz).symm
  have hD := T.affineBodyNormalizerInverse_fderivWithin_actual hT hEdges p hp hz
  exact congrArg₂ (fun y u : ℂ ↦ F p y x u) hP (congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) hD)

/-- The normalized form of the actual parent in the smoothly reparametrized chart. -/
def compressedNormalizedBodyAdditiveHamiltonianForm (p : B) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  T.affineNormalizedBodyAdditiveHamiltonianForm hT P J hJ (q p) z x

set_option maxHeartbeats 900000 in
theorem compressedNormalizedBodyAdditiveHamiltonianForm_smooth (hEdges : 0 < T.edges) (w : ℂ) :
    ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : B × ℂ × M ↦ T.compressedNormalizedBodyAdditiveHamiltonianForm hT P J hJ p.1 p.2.1 p.2.2 w)
      {p | SewingPositive p.1 ∧ p.2.1 ∈ (T.affineNormalizedBodyParent hT (q p.1)).val.surface} := by
  let F (p : B × ℂ × M) : B × ℂ × M := (q p.1,p.2)
  have hF : ContMDiff Q Q ∞ F :=
    ((T.affineBodyCompressedParameters_contDiff hT).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  change ContMDiffOn Q 𝓘(ℝ) ∞ ((fun p : B × ℂ × M ↦
    T.affineNormalizedBodyAdditiveHamiltonianForm hT P J hJ p.1 p.2.1 p.2.2 w) ∘ F) _
  apply (T.affineNormalizedBodyAdditiveHamiltonianForm_smooth hT P J hJ hEdges w).comp hF.contMDiffOn
  intro p hp
  exact ⟨T.affineBodyCompressedParameters_positive hT p.1 hp.1,hp.2⟩

/-- Exact equality on each centered source region under the literal normalized plumbing gauge. -/
theorem compressedNormalizedBodyAdditiveHamiltonianForm_pullback
    (hPair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (p : B) (hp : SewingPositive p) (v : Fin (T.edges + 1)) {z : ℂ} :
    let r := q p
    let hr := T.affineBodyCompressedParameters_positive hT p hp
    let R := T.affineBodyEndRadii hT p.2
    let C := (U p.2).affineCenteredCutFamily (hU p.2) R r hr
      (T.affineBodyCompressedParameters_inner_lt_outer hT p hp)
    let f := T.affineNormalizedBodyGauge hT v r hr
    z ∈ C.region v → ∀ x w,
      T.compressedNormalizedBodyAdditiveHamiltonianForm hT P J hJ p (f.toFun z) x
        (fderivWithin ℝ f.toFun closedDisc z w) =
        (T.affineBodyPreparedPolygonData hT P J hJ p.2 v).hamiltonianForm z x w := by
  intro r hr R C f hz x w
  let A := (U p.2).affineContract (hU p.2) r (fun e ↦ (hr e).le)
  let g := A.gauge v
  let F := N r hr
  have hzD : z ∈ closedDisc := (C.region_subset_surface v hz).1
  have hBody : r.2 = p.2 := T.affineBodyCompressedParameters_body hT p
  have hG : f = g.trans F := by
    simp only [f,affineNormalizedBodyGauge,g,A,F]
    rw [hBody]
  simp only [hG, compressedNormalizedBodyAdditiveHamiltonianForm, affineNormalizedBodyAdditiveHamiltonianForm,
    dite_eq_left hr, ContinuousLinearMap.comp_apply]
  change T.affineBodyAdditiveHamiltonianForm hT P J hJ r (F.invFun (F.toFun (g.toFun z))) x
    (fderivWithin ℝ F.invFun closedDisc (F.toFun (g.toFun z))
      (fderivWithin ℝ (F.toFun ∘ g.toFun) closedDisc z w)) = _
  rw [F.inverse.1 (g.mapsTo_closed hzD), g.fderivWithin_closedDisc_comp F hzD, ContinuousLinearMap.comp_apply,
    inverse_differential F (g.mapsTo_closed hzD)]
  exact T.compressedBodyAdditiveHamiltonianForm_pullback hT P J hJ hPair p hp v hz x w

/-- Exact pullback for the actual ordered pair labels on every flag of the tree. -/
theorem compressedNormalizedBodyAdditiveHamiltonianForm_labelled_pullback
    (pairs : O × O → StripData form) (p : B) (hp : SewingPositive p) (v : Fin (T.edges + 1)) {z : ℂ} :
    let P : ∀ k : Fin (T.edges + 1), Fin (T.arity k + 1) → StripData form :=
      fun k ↦ pairs ∘ T.punctureLabels k
    let r := q p
    let hr := T.affineBodyCompressedParameters_positive hT p hp
    let R := T.affineBodyEndRadii hT p.2
    let C := (U p.2).affineCenteredCutFamily (hU p.2) R r hr
      (T.affineBodyCompressedParameters_inner_lt_outer hT p hp)
    let f := T.affineNormalizedBodyGauge hT v r hr
    z ∈ C.region v → ∀ x w,
      T.compressedNormalizedBodyAdditiveHamiltonianForm hT P J hJ p (f.toFun z) x
        (fderivWithin ℝ f.toFun closedDisc z w) = (R v).preparedForm (P v) z x w := by
  intro P r hr R C f hz x w
  have hPair (e : Fin T.edges) : P (T.parent e) (T.slot e).succ = P e.succ 0 :=
    congrArg pairs (nodalInput_labels hT e)
  have h := T.compressedNormalizedBodyAdditiveHamiltonianForm_pullback hT P J hJ hPair p hp v hz x w
  rw [affineBodyPreparedPolygonData, AffineEndRadii.polygonData_form] at h
  exact h

end JainFirst.NativeInterface.V2.DomainTree
