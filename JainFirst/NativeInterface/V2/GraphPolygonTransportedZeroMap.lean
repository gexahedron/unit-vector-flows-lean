module

public import JainFirst.NativeInterface.V2.GraphPolygonPhysicalMapJet
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalMapJet

/-! The actual zero tube displacement carries the transported reference map. -/

open Filter Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype E] {n : ℕ} (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option JainFirst.Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) {u : ℂ → Dart E → UnitSphere}
  (A : GraphPolygonReferenceField d₀.val u)

local notation "B" => (Fin (n-2) → ℝ)
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "Tube" => A.tube G φ labels

theorem graphPolygonTransportedTubeMap_zero_germ
    {p : B} (hp : p ∈ (Mₐ).transportParameters) {w : ℂ} (hw : w ∈ openDisc) :
    graphPolygonTransportedTubeMap G φ labels hn d₀ A p (fun _ ↦ 0)
      =ᶠ[𝓝 ((Mₐ).discTransport p w)] u ∘ (Mₐ).discTransportInverse p := by
  have hy := harmonicSourceTransport_mapsTo_openDisc hn d₀ p hw
  have hm : ((Mₐ).domain p).surface ∈ 𝓝 ((Mₐ).discTransport p w) :=
    mem_of_superset (isOpen_ball.mem_nhds hy) (DiscBoundaryExpansion.openDisc_subset_surface ((Mₐ).domain p))
  obtain ⟨hBij,hLeft,_,_,_,_⟩ := harmonicNormalizedSource_transport_realized hn d₀ hp
  have hMaps := hLeft.mapsTo hBij.2.2
  filter_upwards [hm] with z hz
  change (Tube) ((Mₐ).discTransportInverse p z,0) = u ((Mₐ).discTransportInverse p z)
  exact A.tube_zero G φ labels (hMaps hz)

end JainFirst.NativeInterface.V2
