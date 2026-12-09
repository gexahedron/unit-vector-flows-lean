module

public import JainFirst.NativeInterface.V2.BlockAmbientPerturbations
public import JainFirst.NativeInterface.V2.HarmonicTransportedFrame
public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.NativeInterface.V2.HarmonicTransportedFrame
import all JainFirst.NativeInterface.V2.HarmonicSourceAmbient

/-! The actual perturbation coefficients in harmonic moving source coordinates. -/

open Bundle Complex Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n-2) → ℝ)

/-- The ambient source frame and the moving angular block fields are jointly
regular on this actual open finite-dimensional domain. -/
def harmonicBlockCoefficientGuard : Set (B × ℂ) :=
  {q ∈ harmonicTransportedFrameGuard hn d₀ δ |
    BlockAmbientSource ((A).domain q.1) ((A).discTransport q.1 q.2)}

theorem harmonicBlockCoefficientGuard_of_surface {p : B} (hp : p ∈ (A).transportParameters)
    {z : ℂ} (hz : z ∈ d₀.val.surface) : (p,z) ∈ harmonicBlockCoefficientGuard hn d₀ δ :=
  ⟨harmonicTransportedFrameGuard_of_surface hn d₀ δ hp hz,
    blockAmbientSource_of_surface _ ((A).discTransport_mapsTo hp hz)⟩

theorem isOpen_harmonicBlockCoefficientGuard : IsOpen (harmonicBlockCoefficientGuard hn d₀ δ) := by
  apply isOpen_iff_mem_nhds.2
  intro q hq
  have hτ := harmonicSourceTransport_contDiffAt_of_guard hn d₀ hq.1.1
  have hd : ContDiffAt ℝ ∞ (fun w : B × ℂ ↦ ((A).domain w.1).angle) q :=
    ((harmonicNormalizedSource_angle_contDiff hn d₀).comp contDiff_fst).contDiffAt
  have h := blockAmbientSource_eventually (d := (A).domain ∘ Prod.fst) hd hτ hq.2
  filter_upwards [(isOpen_harmonicTransportedFrameGuard hn d₀ δ).mem_nhds hq.1,h] with w hw ht
  exact ⟨hw,ht⟩

/-- The first pushed direction and its physical complex partner. -/
def harmonicPhysicalDirection (partner : Bool) (q : B × ℂ) : ℂ :=
  let v := harmonicTransportedFrame hn d₀ δ q (1,0)
  if partner then I * v else v

theorem harmonicPhysicalDirection_contDiffAt (partner : Bool) {q : B × ℂ}
    (hq : q ∈ harmonicSourceAmbientGuard hn d₀) :
    ContDiffAt ℝ ∞ (harmonicPhysicalDirection hn d₀ δ partner) q := by
  have h := (harmonicTransportedFrame_contDiffAt hn d₀ δ hq).clm_apply
    (contDiffAt_const (c := ((1,0) : ℝ × ℝ)))
  cases partner
  · exact h
  · exact contDiffAt_const.mul h

/-- Finite pair Hamiltonian data for either physical source direction. -/
def harmonicBlockHamiltonianFeatures (partner : Bool) (q : B × ℂ) : ConsecutiveMarkBlock n → ℝ × ℝ :=
  blockDirectionalHamiltonianFeatures ((A).domain q.1) ((A).discTransport q.1 q.2)
    (harmonicPhysicalDirection hn d₀ δ partner q)

theorem harmonicBlockHamiltonianFeatures_contDiffAt (partner : Bool) {q : B × ℂ}
    (hq : q ∈ harmonicBlockCoefficientGuard hn d₀ δ) :
    ContDiffAt ℝ ∞ (harmonicBlockHamiltonianFeatures hn d₀ δ partner) q := by
  let φ (w : B × ℂ) : (B × ℂ) × ℂ :=
    ((w.1,(A).discTransport w.1 w.2), harmonicPhysicalDirection hn d₀ δ partner w)
  have hφ : ContDiffAt ℝ ∞ φ q :=
    (contDiffAt_fst.prodMk (harmonicSourceTransport_contDiffAt_of_guard hn d₀ hq.1.1)).prodMk
      (harmonicPhysicalDirection_contDiffAt hn d₀ δ partner hq.1.1)
  have hh := blockDirectionalHamiltonianFeatures_contDiffAt (d := (A).domain) (q := (φ q).1)
    (v := (φ q).2) (harmonicNormalizedSource_angle_contDiff hn d₀).contDiffAt hq.2
  exact hh.comp q (f := φ) hφ

section Perturbation

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J) (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
  (X : Fin (n+1) → O)

local notation "G" => blockFloerGeometry P J hJ degree

/-- The genuine Hamiltonian evaluated on a physical direction, reconstructed
from its finite angular block functions. -/
def harmonicDirectionalHamiltonian (partner : Bool) (q : B × ℂ) (x : M) : ℝ :=
  blockFeatureHamiltonian P X (harmonicBlockHamiltonianFeatures hn d₀ δ partner q) x

theorem harmonicDirectionalHamiltonian_eq_native {p : B} (hp : p ∈ (A).transportParameters)
    {z : ℂ} (hz : z ∈ d₀.val.surface) (partner : Bool) (x : M) :
    harmonicDirectionalHamiltonian hn d₀ δ P X partner (p,z) x =
      ((G).polygonData n X ((A).domain p)).hamiltonianForm ((A).discTransport p z) x
        (harmonicPhysicalDirection hn d₀ δ partner (p,z)) := by
  unfold harmonicDirectionalHamiltonian harmonicBlockHamiltonianFeatures
  rw [blockFeatureHamiltonian_eq_form, blockFloerGeometry_form ((A).domain p) hn P X J hJ degree
    ((A).discTransport_mapsTo hp hz) x]

include hJ in
/-- The two Hamiltonian vector fields are jointly smooth after introducing only
finite source features. This is the original Hamiltonian vector field for each direction. -/
theorem harmonicDirectionalHamiltonianVectorField_contMDiffAt (partner : Bool) {q : B × ℂ}
    (hq : q ∈ harmonicBlockCoefficientGuard hn d₀ δ) (x : M) :
    ContMDiffAt (𝓘(ℝ,B × ℂ).prod I) I.tangent ∞
      (fun w : (B × ℂ) × M ↦
        (⟨w.2, form.hamiltonianVectorField (harmonicDirectionalHamiltonian hn d₀ δ P X partner w.1) w.2⟩ :
          TangentBundle I M)) (q,x) := by
  let f := harmonicBlockHamiltonianFeatures hn d₀ δ partner
  have hF := (harmonicBlockHamiltonianFeatures_contDiffAt hn d₀ δ partner hq).contMDiffAt
  have hRead : ContMDiffAt (𝓘(ℝ,B × ℂ).prod I) (𝓘(ℝ,ConsecutiveMarkBlock n → ℝ × ℝ).prod I) ∞
      (fun w : (B × ℂ) × M ↦ (f w.1,w.2)) (q,x) :=
    (hF.comp (q,x) contMDiffAt_fst).prodMk contMDiffAt_snd
  exact (blockFeatureHamiltonianVectorField_contMDiff P X hJ.isNondegenerate).contMDiffAt.comp (q,x) hRead

/-- The chosen target structure over the transported source point. -/
def harmonicBlockTransportedStructure (q : B × ℂ) : SmoothAlmostComplexStructure I M :=
  blockStructure P X hJ ((A).domain q.1) ((A).discTransport q.1 q.2)

theorem harmonicBlockTransportedStructure_eq_native {p : B} (hp : p ∈ (A).transportParameters)
    {z : ℂ} (hz : z ∈ d₀.val.surface) :
    harmonicBlockTransportedStructure hn d₀ P J hJ X (p,z) =
      ((G).polygonData n X ((A).domain p)).complexStructure ((A).discTransport p z) :=
  (blockFloerGeometry_structure ((A).domain p) hn P X J hJ degree
    ((A).discTransport_mapsTo hp hz)).symm

theorem harmonicBlockTransportedStructure_contMDiffAt {q : B × ℂ}
    (hq : q ∈ harmonicBlockCoefficientGuard hn d₀ δ) (x : M) :
    ContMDiffAt (𝓘(ℝ,B × ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun w : (B × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) w.2
        ((harmonicBlockTransportedStructure hn d₀ P J hJ X w.1).toEndomorphism w.2)) (q,x) := by
  let r (w : B × ℂ) : B × ℂ := (w.1,(A).discTransport w.1 w.2)
  have hr : ContDiffAt ℝ ∞ r q :=
    contDiffAt_fst.prodMk (harmonicSourceTransport_contDiffAt_of_guard hn d₀ hq.1.1)
  have hRead : ContMDiffAt (𝓘(ℝ,B × ℂ).prod I) (𝓘(ℝ,B × ℂ).prod I) ∞
      (fun w : (B × ℂ) × M ↦ (r w.1,w.2)) (q,x) :=
    (hr.contMDiffAt.comp (q,x) contMDiffAt_fst).prodMk contMDiffAt_snd
  exact (blockAmbientStructure_contMDiffAt (d := (A).domain) P X hJ (q := r q) x
    (harmonicNormalizedSource_angle_contDiff hn d₀).contDiffAt hq.2).comp (q,x) hRead

end Perturbation
end JainFirst.NativeInterface.V2
