module

public import JainFirst.Floer.AffineNormalizedCenteredHamiltonian
public import JainFirst.NativeInterface.V2.AffineParentFrame
public import JainFirst.NativeInterface.V2.AffineBodyParent
public import JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.Floer.AffineNormalizedCenteredHamiltonian
import all JainFirst.Floer.AffineBodyTransportedHamiltonian
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts

/-! Marked normalization of a previously chosen affine Hamiltonian family. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  (T : DomainTree O) (hT : T.Valid)

local notation "B" => SewingParameters T.edges T.bodyCount
local notation "N" => (fun p hp ↦ stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT p hp))
local notation "U" => (fun p : B ↦ T.withComponentDomains (T.bodyDomains hT (Prod.snd p)))
local notation "hU" => (fun p : B ↦ withComponentDomains_valid hT (T.bodyDomains hT (Prod.snd p)))
local notation "Q" => ModelWithCorners.prod (𝓘(ℝ,B)) (ModelWithCorners.prod (𝓘(ℝ,ℂ)) I)

include hT in
def normalizedAffineBodyCovectorFamily (F : B → ℂ → M → ℂ →L[ℝ] ℝ)
    (p : B) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ := by
  classical
  exact if hp : SewingPositive p then
    let d := T.affineBodyPositiveDomain hT p hp
    let f : DiscAutomorphism := stableNormalizer (T.sewnArity_stable hT) d
    (F p (f.invFun z) x).comp (fderivWithin ℝ f.invFun closedDisc z)
  else 0

variable (F : SewingParameters T.edges T.bodyCount → ℂ → M → ℂ →L[ℝ] ℝ)

set_option maxHeartbeats 900000 in
theorem normalizedAffineBodyCovectorFamily_smooth
    (hF : ∀ w : ℂ, ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : B × ℂ × M ↦ F p.1 p.2.1 p.2.2 w)
      {p | (p.1,p.2.1) ∈ T.affineBodyRawPositiveSurface hT})
    (hEdges : 0 < T.edges) (w : ℂ) :
    ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : B × ℂ × M ↦ T.normalizedAffineBodyCovectorFamily hT F p.1 p.2.1 p.2.2 w)
      {p | (p.1,p.2.1) ∈ T.affineNormalizedBodyPositiveSurface hT} := by
  let g := T.affineBodyNormalizerInverse hT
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
  refine (hamiltonianForm_movingPullback_smooth (I := I) F (D := D) hF hg hMap w).congr ?_
  rintro ⟨p,z,x⟩ ⟨hp,hz⟩
  change SewingPositive p at hp
  change z ∈ (T.affineNormalizedBodyParent hT p).val.surface at hz
  rw [normalizedAffineBodyCovectorFamily, dite_eq_left hp, ContinuousLinearMap.comp_apply]
  have hP := (T.affineBodyNormalizerInverse_eq_actual hT hEdges p hp hz).symm
  have hD := T.affineBodyNormalizerInverse_fderivWithin_actual hT hEdges p hp hz
  exact congrArg₂ (fun y u : ℂ ↦ F p y x u) hP (congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) hD)

omit [MetricSpace M] in
/-- The normalization cancels in the exact source pullback, including at
boundary points of the source disc. -/
theorem normalizedAffineBodyCovectorFamily_pullback
    (p : B) (hp : SewingPositive p) (v : Fin (T.edges + 1)) {z : ℂ} (hz : z ∈ closedDisc)
    (x : M) (w : ℂ) :
    let a := ((U p).affineContract (hU p) p (fun e ↦ (hp e).le)).gauge v
    let f := T.affineNormalizedBodyGauge hT v p hp
    T.normalizedAffineBodyCovectorFamily hT F p (f.toFun z) x
      (fderivWithin ℝ f.toFun closedDisc z w) =
      F p (a.toFun z) x (fderivWithin ℝ a.toFun closedDisc z w) := by
  intro a f
  let n := N p hp
  have hf : f = a.trans n := by
    rfl
  rw [hf, normalizedAffineBodyCovectorFamily, dite_eq_left hp, ContinuousLinearMap.comp_apply]
  change F p (n.invFun (n.toFun (a.toFun z))) x
    (fderivWithin ℝ n.invFun closedDisc (n.toFun (a.toFun z))
      (fderivWithin ℝ (n.toFun ∘ a.toFun) closedDisc z w)) = _
  rw [n.inverse.1 (a.mapsTo_closed hz), a.fderivWithin_closedDisc_comp n hz, ContinuousLinearMap.comp_apply,
    inverse_differential n (a.mapsTo_closed hz)]

end JainFirst.NativeInterface.V2.DomainTree
