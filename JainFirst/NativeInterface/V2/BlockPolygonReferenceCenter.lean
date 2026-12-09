module

public import JainFirst.NativeInterface.V2.BlockPolygonResidualWindow
public import JainFirst.NativeInterface.V2.HarmonicSourceInterior
public import JainFirst.NativeInterface.V2.PolygonResidualGerm
import all JainFirst.NativeInterface.V2.BlockPolygonResidualWindow
import all JainFirst.NativeInterface.Data

/-! The exact centered reference residual in the chosen harmonic transport. -/

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {n : ℕ}
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ) {u : ℂ → M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J) (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  (X : Fin (n+1) → O)

local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "Geom" => blockFloerGeometry (L := L) P J hJ degree
local notation "Zeroth" => harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u

/-- At the original normalized domain the transported reference remains an exact solution. -/
theorem harmonicBlockReferenceResidual_center_zero
    (hZero : PerturbedCR (I := I) (form := form) (d := d₀.val) ((Geom).polygonData n X d₀.val) u)
    {w : ℂ} (hw : w ∈ Floer.openDisc) :
    (Zeroth) (harmonicNormalizedSourceCenter hn d₀) w = 0 := by
  let c := harmonicNormalizedSourceCenter hn d₀
  let τ := (Mₐ).discTransport c
  let σ := (Mₐ).discTransportInverse c
  let Qp := (Geom).polygonData n X ((Mₐ).domain c)
  have hc : c ∈ (Mₐ).transportParameters := harmonicNormalizedSource_center_mem hn d₀
  have hd : ((Mₐ).domain c) = d₀.val := harmonicNormalizedSource_center hn d₀
  obtain ⟨hBij,hInv,_,_,hτ,hσ⟩ := harmonicNormalizedSource_transport_realized hn d₀ hc
  have hInvId : EqOn σ id d₀.val.surface := by
    intro z hz
    have h := hInv hz
    change σ (τ z) = z at h
    rw [show τ z = z from harmonicNormalizedSource_center_id hn d₀ hz] at h
    exact h
  have hCR (d : Domain n) (ht : d = d₀.val) : PerturbedCR ((Geom).polygonData n X d) (u ∘ σ) := by
    subst d
    intro z hz
    have hmem : d₀.val.surface ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz)
      (DiscBoundaryExpansion.openDisc_subset_surface d₀.val)
    have hEq : u ∘ σ =ᶠ[𝓝 z] u :=
      ((hInvId.eventuallyEq_of_mem hmem).fun_comp u)
    let Q := (Geom).polygonData n X d₀.val
    have h1 : (1 : ℂ) ≠ 0 := one_ne_zero
    have hP : (Q.residualAlong u z 1 : E) = 0 :=
      (Q.residualAlong_eq_zero_iff u z h1).2 (hZero z hz)
    have hEq' : (Q.residualAlong (u ∘ σ) z 1 : E) = (Q.residualAlong u z 1 : E) :=
      polygonResidualAlong_eq_of_eventuallyEq (I := I) Q hEq 1
    exact (Q.residualAlong_eq_zero_iff (u ∘ σ) z h1).1 (hEq'.trans hP)
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  exact (cylindricalPolygonResidual_eq_zero_iff
    (harmonicPolygonSobolevData_valid d₀.val hn δ) Qp (u ∘ σ) hτ hσ hBij.1 hInv hwS).2
    (hCR ((Mₐ).domain c) hd (τ w) (harmonicSourceTransport_mapsTo_openDisc hn d₀ c hw))

end JainFirst.NativeInterface.V2
