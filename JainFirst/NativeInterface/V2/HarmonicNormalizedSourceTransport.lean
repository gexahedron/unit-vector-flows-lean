module

public import JainFirst.NativeInterface.V2.AffineDomainTransportSides
public import JainFirst.NativeInterface.V2.NormalizedArityCoordinates
public import JainFirst.Floer.AffineHarmonicEndRadii
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineDomainTransportInverse
import all JainFirst.NativeInterface.V2.AffineDomainTransportPlane
import all JainFirst.Floer.AffineAnchoredEndCharts
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! The actual source transport centered at any normalized stable marked disc. -/

open Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n)

/-- The normalized-domain manifold chart in the exact `n - 2` coordinates. -/
def harmonicNormalizedDomainChart : OpenPartialHomeomorph (Fin (n-2) → ℝ) (NormalizedDomain n) :=
  (normalizedDomainArityHomeomorph n hn).isOpenEmbedding.toOpenPartialHomeomorph _

theorem harmonicNormalizedDomainChart_source : (harmonicNormalizedDomainChart hn).source = univ := by
  unfold harmonicNormalizedDomainChart
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _

theorem harmonicNormalizedDomainChart_apply (p : Fin (n-2) → ℝ) :
    harmonicNormalizedDomainChart hn p = normalizedDomainArityHomeomorph n hn p := by
  unfold harmonicNormalizedDomainChart
  exact congr_fun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) p

/-- The original reference disc and all actual normalized domains at this arity,
with the same selected harmonic charts used in the Floer geometry. -/
def harmonicNormalizedSource : MovingAffineEnds (Fin (n-2) → ℝ) n ((by decide : 1 ≤ 2).trans hn) where
  reference := d₀.val
  domain := fun p ↦ (normalizedDomainArityHomeomorph n hn p).val
  referenceRadii := harmonicAffineEndRadii d₀.val hn
  radii := fun p ↦ harmonicAffineEndRadii (normalizedDomainArityHomeomorph n hn p).val hn

local notation "A" => harmonicNormalizedSource hn d₀

/-- The marked reference point in global normalized coordinates. -/
def harmonicNormalizedSourceCenter : Fin (n-2) → ℝ :=
  (normalizedDomainArityHomeomorph n hn).symm d₀

theorem harmonicNormalizedSource_domain (p : Fin (n-2) → ℝ) :
    (A).domain p = (harmonicNormalizedDomainChart hn p).val := by
  rw [harmonicNormalizedDomainChart_apply]
  rfl

theorem harmonicNormalizedSource_center : (A).domain (harmonicNormalizedSourceCenter hn d₀) = d₀.val := by
  exact congrArg Subtype.val ((normalizedDomainArityHomeomorph n hn).apply_symm_apply d₀)

theorem harmonicNormalizedSource_angle_contDiff : ContDiff ℝ ∞ (fun p ↦ ((A).domain p).angle) :=
  normalizedDomainArityHomeomorph_angle_contDiff n hn

private theorem harmonicNormalizedSource_center_contDiff (i : Fin (n+1)) :
    ContDiff ℝ ∞ (fun p ↦ ((A).radii p).center i) := by
  cases i using Fin.cases with
  | zero =>
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact contDiffAt_finiteCoordinate (harmonicNormalizedSource_angle_contDiff hn d₀).contDiffAt _
  | succ i =>
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact contDiffAt_finiteCoordinate (harmonicNormalizedSource_angle_contDiff hn d₀).contDiffAt i

private theorem harmonicNormalizedSource_radius_contDiff (i : Fin (n+1)) :
    ContDiff ℝ ∞ (fun p ↦ ((A).radii p).radius i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  cases i using Fin.cases with
  | zero =>
    exact harmonicAffineEndRadii_output_contDiffAt (d := (A).domain) (a := p) hn
      (harmonicNormalizedSource_angle_contDiff hn d₀).contDiffAt
  | succ i =>
    exact harmonicAffineEndRadii_input_contDiffAt (d := (A).domain) (a := p) hn
      (harmonicNormalizedSource_angle_contDiff hn d₀).contDiffAt i

private theorem harmonicNormalizedSource_centerRadii (i : Fin (n+1)) :
    (((A).radii (harmonicNormalizedSourceCenter hn d₀)).center i = (A).referenceRadii.center i) ∧
      (((A).radii (harmonicNormalizedSourceCenter hn d₀)).radius i = (A).referenceRadii.radius i) := by
  let f (d : NormalizedDomain n) : ℝ × ℝ :=
    ((harmonicAffineEndRadii d.val hn).center i, (harmonicAffineEndRadii d.val hn).radius i)
  have h := congrArg f ((normalizedDomainArityHomeomorph n hn).apply_symm_apply d₀)
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem harmonicNormalizedSource_isOpen : IsOpen (A).transportParameters :=
  (A).transportParameters_isOpen (harmonicNormalizedSource_center_contDiff hn d₀)
    (harmonicNormalizedSource_radius_contDiff hn d₀)

theorem harmonicNormalizedSource_center_mem :
    harmonicNormalizedSourceCenter hn d₀ ∈ (A).transportParameters :=
  (A).mem_transportParameters_of_center _ (fun i ↦ (harmonicNormalizedSource_centerRadii hn d₀ i).1)
    (fun i ↦ (harmonicNormalizedSource_centerRadii hn d₀ i).2)

theorem harmonicNormalizedSource_center_id :
    EqOn ((A).discTransport (harmonicNormalizedSourceCenter hn d₀)) id d₀.val.surface :=
  (A).discTransport_at_center _ (harmonicNormalizedSource_center hn d₀)
    (fun i ↦ (harmonicNormalizedSource_centerRadii hn d₀ i).1)
    (fun i ↦ (harmonicNormalizedSource_centerRadii hn d₀ i).2)

theorem harmonicNormalizedSource_transport_contDiffAt (p : Fin (n-2) → ℝ) {z : ℂ}
    (hz : z ∈ d₀.val.surface) :
    ContDiffAt ℝ ∞ (fun x : (Fin (n-2) → ℝ) × ℂ ↦ (A).discTransport x.1 x.2) (p,z) :=
  (A).discTransport_contDiffAt (harmonicNormalizedSource_center_contDiff hn d₀)
    (harmonicNormalizedSource_radius_contDiff hn d₀) (harmonicNormalizedSource_angle_contDiff hn d₀) p hz

theorem harmonicNormalizedSource_inverse_contDiffAt {p : Fin (n-2) → ℝ} (hp : p ∈ (A).transportParameters)
    {z : ℂ} (hz : z ∈ ((A).domain p).surface) :
    ContDiffAt ℝ ∞ (fun x : (Fin (n-2) → ℝ) × ℂ ↦ (A).discTransportInverse x.1 x.2) (p,z) :=
  (A).discTransportInverse_contDiffAt (harmonicNormalizedSource_center_contDiff hn d₀)
    (harmonicNormalizedSource_radius_contDiff hn d₀) (harmonicNormalizedSource_angle_contDiff hn d₀) hp hz

theorem harmonicNormalizedSource_transport_contDiffOn (p : Fin (n-2) → ℝ) :
    ContDiffOn ℝ ∞ ((A).discTransport p) d₀.val.surface :=
  (A).discTransport_contDiffOn (harmonicNormalizedSource_center_contDiff hn d₀)
    (harmonicNormalizedSource_radius_contDiff hn d₀) (harmonicNormalizedSource_angle_contDiff hn d₀) p

theorem harmonicNormalizedSource_inverse_contDiffOn {p : Fin (n-2) → ℝ} (hp : p ∈ (A).transportParameters) :
    ContDiffOn ℝ ∞ ((A).discTransportInverse p) ((A).domain p).surface :=
  (A).discTransportInverse_contDiffOn (harmonicNormalizedSource_center_contDiff hn d₀)
    (harmonicNormalizedSource_radius_contDiff hn d₀) (harmonicNormalizedSource_angle_contDiff hn d₀) hp

/-- The geometric source clause of the native polygon chart for each parameter
in the actual open neighborhood. -/
theorem harmonicNormalizedSource_transport_realized {p : Fin (n-2) → ℝ}
    (hp : p ∈ (A).transportParameters) :
    BijOn ((A).discTransport p) d₀.val.surface ((A).domain p).surface ∧
    LeftInvOn ((A).discTransportInverse p) ((A).discTransport p) d₀.val.surface ∧
    RightInvOn ((A).discTransportInverse p) ((A).discTransport p) ((A).domain p).surface ∧
    (∀ i, MapsTo ((A).discTransport p) (d₀.val.side i) (((A).domain p).side i)) ∧
    ContDiffOn ℝ ∞ ((A).discTransport p) d₀.val.surface ∧
    ContDiffOn ℝ ∞ ((A).discTransportInverse p) ((A).domain p).surface :=
  ⟨(A).discTransport_bijOn hp, (A).discTransportInverse_left hp, (A).discTransportInverse_right hp,
    (A).discTransport_mapsTo_side hp, harmonicNormalizedSource_transport_contDiffOn hn d₀ p,
    harmonicNormalizedSource_inverse_contDiffOn hn d₀ hp⟩

end JainFirst.NativeInterface.V2
