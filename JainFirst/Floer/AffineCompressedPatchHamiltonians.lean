module

public import JainFirst.Floer.AffineSelectedPatchHamiltonian
public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredCover
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredCover
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredParentGuard
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts

/-! The selected Hamiltonian on the same actual centered sewing atlas. -/

public noncomputable section

open Complex Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (T : DomainTree O) (hT : T.Valid)

local notation "B" => SewingParameters T.edges T.bodyCount
local notation "U" => (fun p : B ↦ T.withComponentDomains (T.bodyDomains hT (Prod.snd p)))
local notation "hU" => (fun p : B ↦ withComponentDomains_valid hT (T.bodyDomains hT (Prod.snd p)))

variable (R : T.AffineBodyRadii hT) (hR : T.AffineBodyRadiiRegular hT R)
  (D : ∀ (u : Fin T.bodyCount → ℝ) (v : Fin (T.edges + 1)), PolygonData (T.bodyDomains hT u v) form)
  (P : ∀ v : Fin (T.edges + 1), Fin (T.arity v + 1) → StripData form)

local notation "q" => T.affineBodyCompressedParametersWith hT R
local notation "patch" => T.affineNormalizedCenteredSewingPatchWith hT R
local notation "K" => T.compressedNormalizedBodySelectedAdditiveForm hT D P R

include hR in
private theorem centeredPatchWith_open (v : Fin (T.edges + 1)) :
    let C := patch v
    IsOpen {u : {u : B × ℂ | u.2 ∈ (C.componentDomain u.1).surface} | u.val ∈ C.region} := by
  dsimp only
  simp only [affineNormalizedCenteredSewingPatchWith_component]
  exact T.affineNormalizedCenteredSewingPatchWith_region_open hT R hR v

private theorem centeredPatchWith_source_cut (p : B) (hp : SewingPositive p) (v : Fin (T.edges + 1))
    {z : ℂ} (hz : (p,z) ∈ (patch v).region) :
    let r := q p
    let hr := T.affineBodyCompressedParametersWith_positive hT R p hp
    z ∈ ((U r).affineCenteredCutFamily (hU r) (R r.2) r hr
      (T.affineBodyCompressedParametersWith_inner_lt_outer_actual hT R p hp)).region v := by
  have hEq := T.affineNormalizedCenteredSewingPatchWith_positive_region hT R p hp v
  have h := (Set.ext_iff.mp hEq z).mp hz
  simpa only [affineBodyCenteredCutFamilyWith] using h

include hR in
/-- The exact chosen component covector is the literal sewing pullback of
the normalized additive covector, with the derivative on the full component surface. -/
theorem affineNormalizedCenteredSewingPatchWith_selected_additive_form
    (hPlateaus : ∀ u v, (R u v).HamiltonianPlateaus (D u v) (P v))
    (hPair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (p : B) (hp : SewingPositive p) (v : Fin (T.edges + 1)) {z : ℂ}
    (hz : (p,z) ∈ (patch v).region) (x : M) (w : ℂ) :
    let C := patch v
    K p (C.embed p z) x (fderivWithin ℝ (C.embed p) (C.componentDomain p).surface z w) =
      (D p.2 v).hamiltonianForm z x w :=
  T.compressedNormalizedBodySelectedAdditiveForm_patchPullback hT R D P hPlateaus hPair p hp v (patch v)
    (T.centeredPatchWith_open hT R hR v) (T.affineNormalizedCenteredSewingPatchWith_component hT R v p)
    (T.affineNormalizedCenteredSewingPatchWith_eq_actual hT R v p hp) hz
    (T.centeredPatchWith_source_cut hT R p hp v hz) x w

include hR in
/-- A compact set of the moving body at the deepest stratum lies in the
literal selected source region for all nearby sewing parameters. -/
theorem affineNormalizedCenteredSewingPatchWith_eventually_compact
    (v : Fin (T.edges + 1)) (u₀ : Fin T.bodyCount → ℝ)
    {F : Set ℂ} (hF : IsCompact F) (hFS : F ⊆ (T.bodyDomains hT u₀ v).surface) :
    ∀ᶠ p in 𝓝 ((0 : Fin T.edges → ℝ),u₀), ∀ z ∈ F, (p,z) ∈ (patch v).region := by
  let p₀ : B := (0,u₀)
  let C := patch v
  have hA : Continuous (fun p ↦ (C.componentDomain p).angle) := by
    simp only [C,affineNormalizedCenteredSewingPatchWith_component]
    exact (T.bodyDomains_angle_contDiff hT v).continuous.comp continuous_snd
  have hF' : F ⊆ (C.componentDomain p₀).surface := by
    simpa only [C,affineNormalizedCenteredSewingPatchWith_component,p₀] using hFS
  refine C.eventually_compact_subset_region hA (T.centeredPatchWith_open hT R hR v) p₀ hF hF' ?_
  intro z hz
  have hN := T.affineNormalizedCenteredSewingPatchWith_nodal_region hT R v p₀ (fun _ ↦ rfl)
  exact (Set.ext_iff.mp hN z).mpr (hFS hz)

include hR in
/-- The exact coefficient equality on compact subsets of the deepest body
uses the literal normalized gauges at the compressed physical parameters. -/
theorem affineNormalizedCenteredSewingPatchWith_selected_compact_form
    (hPlateaus : ∀ u v, (R u v).HamiltonianPlateaus (D u v) (P v))
    (hPair : ∀ e : Fin T.edges, P (T.parent e) (T.slot e).succ = P e.succ 0)
    (v : Fin (T.edges + 1)) (u₀ : Fin T.bodyCount → ℝ) (ps : ℕ → B) (hp : ∀ k, SewingPositive (ps k))
    (hLim : Tendsto ps atTop (𝓝 ((0 : Fin T.edges → ℝ),u₀)))
    {F : Set ℂ} (hF : IsCompact F) (hFS : F ⊆ (T.bodyDomains hT u₀ v).surface) :
    ∀ᶠ k in atTop, ∀ z ∈ F, ∀ (x : M) (w : ℂ),
      let f := T.affineNormalizedBodyGauge hT v (q (ps k))
        (T.affineBodyCompressedParametersWith_positive hT R (ps k) (hp k))
      K (ps k) (f.toFun z) x (fderivWithin ℝ f.toFun closedDisc z w) =
        (D (ps k).2 v).hamiltonianForm z x w := by
  filter_upwards [hLim.eventually (T.affineNormalizedCenteredSewingPatchWith_eventually_compact hT R hR v u₀ hF hFS)]
    with k hk z hz x w
  exact T.compressedNormalizedBodySelectedAdditiveForm_pullback hT D P R hPlateaus hPair (ps k) (hp k) v x w
    (T.centeredPatchWith_source_cut hT R (ps k) (hp k) v (hk z hz))

end JainFirst.NativeInterface.V2.DomainTree
