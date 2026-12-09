module

public import JainFirst.Floer.AffineMovingPlateauHamiltonians
public import JainFirst.Floer.SewingPatchCompactRegions
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts

/-! Hamiltonian pullbacks using the actual embedding derivative in a centered patch. -/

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
local notation "U" => (fun p : B ↦ T.withComponentDomains (T.bodyDomains hT (Prod.snd p)))
local notation "hU" => (fun p : B ↦ withComponentDomains_valid hT (T.bodyDomains hT (Prod.snd p)))

variable (R : T.AffineBodyRadii hT)
  (D : ∀ (u : Fin T.bodyCount → ℝ) (v : Fin (T.edges + 1)), PolygonData (T.bodyDomains hT u v) form)
  (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)

local notation "q" => T.affineBodyCompressedParametersWith hT R

/-- On a positive retained source, the exact pullback through the selected
centered gauge is also the exact pullback through the patch embedding. -/
theorem compressedNormalizedBodySelectedAdditiveForm_patchPullback
    (hPlateaus : ∀ u v, (R u v).HamiltonianPlateaus (D u v) (P v))
    (hPair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (p : B) (hp : SewingPositive p) (v : Fin (T.edges + 1))
    (C : SewingPatch O T.edges T.bodyCount T.sewnArity (T.arity v))
    (hOpen : IsOpen {w : {w : B × ℂ | w.2 ∈ (C.componentDomain w.1).surface} | w.val ∈ C.region})
    (hBody : C.componentDomain p = T.bodyDomains hT p.2 v)
    (hEmbed : EqOn (C.embed p)
      (T.affineNormalizedBodyGauge hT v (q p) (T.affineBodyCompressedParametersWith_positive hT R p hp)).toFun
      {z | (p,z) ∈ C.region}) {z : ℂ} (hz : (p,z) ∈ C.region)
    (hCut :
      let r := q p
      let hr := T.affineBodyCompressedParametersWith_positive hT R p hp
      z ∈ ((U r).affineCenteredCutFamily (hU r) (R r.2) r hr
        (T.affineBodyCompressedParametersWith_inner_lt_outer_actual hT R p hp)).region v)
    (x : M) (w : ℂ) :
    T.compressedNormalizedBodySelectedAdditiveForm hT D P R p (C.embed p z) x
      (fderivWithin ℝ (C.embed p) (C.componentDomain p).surface z w) =
      (D p.2 v).hamiltonianForm z x w := by
  let r := q p
  let hr := T.affineBodyCompressedParametersWith_positive hT R p hp
  let f := T.affineNormalizedBodyGauge hT v r hr
  let A := (U r).affineCenteredCutFamily (hU r) (R r.2) r hr
    (T.affineBodyCompressedParametersWith_inner_lt_outer_actual hT R p hp)
  have hz' := A.region_subset_surface v hCut
  have hQ : r.2 = p.2 := T.affineBodyCompressedParametersWith_body hT R p
  have hzS : z ∈ (C.componentDomain p).surface := by
    rw [hBody, ← hQ]
    exact hz'
  have hd := C.embed_fderivWithin_eq_of_gauge hOpen p hzS hz f hEmbed
  rw [hEmbed hz, hd]
  exact T.compressedNormalizedBodySelectedAdditiveForm_pullback hT D P R hPlateaus hPair p hp v x w hCut

end JainFirst.NativeInterface.V2.DomainTree
