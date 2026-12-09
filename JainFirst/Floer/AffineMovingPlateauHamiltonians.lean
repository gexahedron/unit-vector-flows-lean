module

public import JainFirst.Floer.AffineHamiltonianPlateaus
public import JainFirst.Floer.AffineBodyNormalizedCovectors
public import JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineMovingCenteredHamiltonian
import all JainFirst.Floer.AffineNormalizedCenteredHamiltonian
import all JainFirst.Floer.AffineBodyTransportedHamiltonian
import all JainFirst.Floer.AffineTreeAdditiveHamiltonian
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts

/-! Transport the exact component profiles of an already assigned moving polygon family. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (T : DomainTree O) (hT : T.Valid)

local notation "B" => SewingParameters T.edges T.bodyCount
local notation "Body" => Fin T.bodyCount → ℝ
local notation "U" => (fun p : B ↦ T.withComponentDomains (T.bodyDomains hT (Prod.snd p)))
local notation "hU" => (fun p : B ↦ withComponentDomains_valid hT (T.bodyDomains hT (Prod.snd p)))
local notation "Q" => ModelWithCorners.prod (𝓘(ℝ,B)) (ModelWithCorners.prod (𝓘(ℝ,ℂ)) I)

variable (D : ∀ (u : Fin T.bodyCount → ℝ) (v : Fin (T.edges + 1)), PolygonData (T.bodyDomains hT u v) form)
  (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)

/-- The same sum, with the original selected polygon data at each body parameter. -/
def affineBodySelectedAdditiveForm (p : B) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (U p).affineTreeAdditiveHamiltonianForm (hU p) (D p.2) P p z x

variable (hD : ∀ (v : Fin (T.edges + 1)) (w : ℂ),
    ContMDiffOn (𝓘(ℝ,SewingParameters T.edges T.bodyCount).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
    (fun p : SewingParameters T.edges T.bodyCount × ℂ × M ↦ (D p.1.2 v).hamiltonianForm p.2.1 p.2.2 w)
    {p | p.2.1 ∈ (T.bodyDomains hT p.1.2 v).surface})

include hD in
theorem affineBodySelectedAdditiveForm_smooth (w : ℂ) :
    ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : B × ℂ × M ↦ T.affineBodySelectedAdditiveForm hT D P p.1 p.2.1 p.2.2 w)
      {p | (p.1,p.2.1) ∈ T.affineBodyRawPositiveSurface hT} := by
  let S : Set (B × ℂ × M) := {p | (p.1,p.2.1) ∈ T.affineBodyRawPositiveSurface hT}
  let F (v : Fin (T.edges + 1)) (p : B × ℂ × M) :=
    T.affineBodyTransportedForm hT v (fun u ↦ D u v) p.1 p.2.1 p.2.2 w
  let d (e : Fin T.edges) (u : Body) := affineNeckDomain (T.bodyDomains hT u (T.parent e)) (T.slot e)
  let C (e : Fin T.edges) (u : Body) : PolygonData (d e u) form :=
    (T.withComponentDomains (T.bodyDomains hT u)).affineRootNeckData P e
  let N (e : Fin T.edges) (p : B × ℂ × M) :=
    T.affineBodyTransportedForm hT (T.parent e) (C e) p.1 p.2.1 p.2.2 w
  have hF : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p ↦ ∑ v, F v p) S :=
    contMDiffOn_finsetSum fun v _ ↦ T.affineBodyTransportedForm_smooth hT v (fun u ↦ D u v) (hD v) w
  have hN : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p ↦ ∑ e, N e p) S :=
    contMDiffOn_finsetSum fun e _ ↦ T.affineBodyTransportedForm_smooth hT (T.parent e) (C e)
      (T.neckBodyForm_smooth hT P e) w
  simp only [affineBodySelectedAdditiveForm, affineTreeAdditiveHamiltonianForm, sub_apply, sum_apply]
  change ContMDiffOn Q 𝓘(ℝ) ∞ (fun p ↦ (∑ v, F v p) - ∑ e, N e p) S
  exact hF.sub hN

variable (R : T.AffineBodyRadii hT)

local notation "compress" => T.affineBodyCompressedParametersWith hT R

def compressedNormalizedBodySelectedAdditiveForm (p : B) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  T.normalizedAffineBodyCovectorFamily hT (T.affineBodySelectedAdditiveForm hT D P) (compress p) z x

variable (hInput : ∀ (v : Fin (T.edges + 1)) (i : Fin (T.arity v)), ContDiff ℝ ∞ (fun u ↦ (R u v).input i))
  (hOutput : ∀ v : Fin (T.edges + 1), ContDiff ℝ ∞ (fun u ↦ (R u v).output))

include hD hInput hOutput in
set_option maxHeartbeats 900000 in
theorem compressedNormalizedBodySelectedAdditiveForm_smooth (hEdges : 0 < T.edges) (w : ℂ) :
    ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : B × ℂ × M ↦ T.compressedNormalizedBodySelectedAdditiveForm hT D P R p.1 p.2.1 p.2.2 w)
      {p | SewingPositive p.1 ∧ p.2.1 ∈ (T.affineNormalizedBodyParent hT (compress p.1)).val.surface} := by
  let F (p : B × ℂ × M) : B × ℂ × M := (compress p.1,p.2)
  have hF : ContMDiff Q Q ∞ F :=
    ((T.affineBodyCompressedParametersWith_contDiff hT R hInput hOutput).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  let K := T.normalizedAffineBodyCovectorFamily hT (T.affineBodySelectedAdditiveForm hT D P)
  have hK := T.normalizedAffineBodyCovectorFamily_smooth (I := I) hT _
    (T.affineBodySelectedAdditiveForm_smooth hT D P hD) hEdges w
  change ContMDiffOn Q 𝓘(ℝ) ∞ ((fun p : B × ℂ × M ↦ K p.1 p.2.1 p.2.2 w) ∘ F) _
  apply hK.comp hF.contMDiffOn
  intro p hp
  exact ⟨T.affineBodyCompressedParametersWith_positive hT R p.1 hp.1,hp.2⟩

/-- Exact pullback for the already assigned lower-arity data in the same
positive normalized atlas and its actual centered cuts. -/
theorem compressedNormalizedBodySelectedAdditiveForm_pullback
    (hPlateaus : ∀ u v, (R u v).HamiltonianPlateaus (D u v) (P v))
    (hPair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (p : B) (hp : SewingPositive p) (v : Fin (T.edges + 1)) {z : ℂ} (x : M) (w : ℂ) :
    let r := compress p
    let hr := T.affineBodyCompressedParametersWith_positive hT R p hp
    let C := (U r).affineCenteredCutFamily (hU r) (R r.2) r hr
      (T.affineBodyCompressedParametersWith_inner_lt_outer_actual hT R p hp)
    let f := T.affineNormalizedBodyGauge hT v r hr
    z ∈ C.region v → T.compressedNormalizedBodySelectedAdditiveForm hT D P R p (f.toFun z) x
      (fderivWithin ℝ f.toFun closedDisc z w) = (D p.2 v).hamiltonianForm z x w := by
  intro r hr C f hz
  have hzD : z ∈ closedDisc := (C.region_subset_surface v hz).1
  rw [compressedNormalizedBodySelectedAdditiveForm]
  change T.normalizedAffineBodyCovectorFamily hT (T.affineBodySelectedAdditiveForm hT D P) r
    (f.toFun z) x (fderivWithin ℝ f.toFun closedDisc z w) = _
  rw [T.normalizedAffineBodyCovectorFamily_pullback hT _ r hr v hzD]
  have h := (U r).affineTreeAdditiveHamiltonianForm_centeredPullback_of_plateaus (hU r) (R r.2)
    (D r.2) P (hPlateaus r.2) r hr (T.affineBodyCompressedParametersWith_inner_lt_outer_actual hT R p hp)
    hPair v hz x w
  rw [show p.2 = r.2 from (T.affineBodyCompressedParametersWith_body hT R p).symm]
  exact h

end JainFirst.NativeInterface.V2.DomainTree
