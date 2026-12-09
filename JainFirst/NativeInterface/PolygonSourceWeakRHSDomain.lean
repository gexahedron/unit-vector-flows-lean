module

public import JainFirst.NativeInterface.PolygonSourceWeakRHS

/-! Normalizing the physical right-hand side on the same relative coefficient
neighborhood retains the graph and the actual complex principal field. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d e : Domain n} {S : SobolevData} {τ σ : ℂ → ℂ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem exists_polygonPhysicalWeakRHS_of_transport
    (hS : S.Valid d) (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hMapsInv : MapsTo σ e.surface d.surface)
    (hInv : LeftInvOn σ τ d.surface)
    (J : ℂ → V → V →L[ℝ] V) (R : ℂ → V → V) (f : ℂ → V)
    (hRaw : ∃ U : Set (ℂ × V), IsOpen U ∧
      ContDiffOn ℝ ∞ (uncurry J) (U ∩ (e.surface ×ˢ univ)) ∧
      ContDiffOn ℝ ∞ (uncurry R) (U ∩ (e.surface ×ˢ univ)) ∧
      (∀ q ∈ U ∩ (e.surface ×ˢ univ), J q.1 q.2 * J q.1 q.2 = -1) ∧
      ∀ z ∈ e.surface, (z,f z) ∈ U) :
    let η (z : ℂ) (x : V) := -((polygonPhysicalCRFactor
      (polygonSourceDirection S d τ (σ z)) (J z x)).inverse (R z x))
    ∃ U : Set (ℂ × V), IsOpen U ∧
      ContDiffOn ℝ ∞ (uncurry J) (U ∩ (e.surface ×ˢ univ)) ∧
      ContDiffOn ℝ ∞ (uncurry η) (U ∩ (e.surface ×ˢ univ)) ∧
      ∀ z ∈ e.surface, (z,f z) ∈ U ∧ J z (f z) * J z (f z) = -1 := by
  obtain ⟨U,hU,hJ,hR,hSq,hClose⟩ := hRaw
  have hProj : MapsTo (Prod.fst : ℂ × V → ℂ) (U ∩ (e.surface ×ˢ univ)) e.surface :=
    fun _ hq ↦ hq.2.1
  have hη := contDiffOn_polygonPhysicalWeakRHS_of_transport
    (J := J) (R := R) hS hτ hσ hMaps hMapsInv hInv hProj hJ hR hSq
  exact ⟨U,hU,hJ,hη,fun z hz ↦ ⟨hClose z hz,hSq (z,f z) ⟨hClose z hz,hz,mem_univ _⟩⟩⟩

end JainFirst.NativeInterface
