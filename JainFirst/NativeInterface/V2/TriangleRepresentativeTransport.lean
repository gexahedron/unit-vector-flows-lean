module

public import JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
public import JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon
import JainFirst.Floer.V4.Cards.NodesDomains
import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
An actual ordered triangle change of coordinates transports the labels, the
native `ComponentLimit`, and compact-uniform collapse of the node maps.
-/

open Filter Function Metric Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

/-- The inverse triangle gauge preserves each ordered open boundary arc. -/
theorem triangleNormalizer_inv_image_side (d : Domain 2) (i : Fin 3) :
    (triangleNormalizer d).invFun '' normalizedTriangle.side i = d.side i := by
  let e : NormalizedDomain 2 := ⟨normalizedTriangle, normalizedTriangle_mem⟩
  let f := triangleNormalizer d
  have h : ∀ j, f.symm.toFun (e.val.puncture j) = d.puncture j := triangleNormalizer_inv_puncture d
  have hs := pullbackNormalizedDomain_image_side d e f.symm h e i
  rw [pullbackNormalizedDomain_self d e f.symm h] at hs
  exact hs

/-- The triangle gauge preserves the full boundary labelling, including the
wrapped output side. -/
theorem triangleNormalizer_image_side (d : Domain 2) (i : Fin 3) :
    (triangleNormalizer d).toFun '' d.side i = normalizedTriangle.side i := by
  let f := triangleNormalizer d
  rw [← triangleNormalizer_inv_image_side d i]
  exact f.inverse.2.image_image' (fun _ hz ↦ (normalizedTriangle.side_subset_surface i hz).1)

private theorem puncture_closed {n : ℕ} (d : Domain n) (i : Fin (n + 1)) :
    d.puncture i ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary i)

/-- A marked change from `e` to `d` transports both the cluster and side
conditions for the same rescaled parent sequence. -/
theorem componentLimit_changeRepresentative {O : Type} {P : Fin 4 → O} {X : Fin 3 → O}
    {ds : ℕ → Domain 3} {d e : Domain 2} {φ : ℕ → DiscAutomorphism} {π : Fin 4 → Fin 3}
    (f : DiscAutomorphism) (hp : ∀ i, f.toFun (e.puncture i) = d.puncture i)
    (hs : ∀ i, MapsTo f.toFun (e.side i) (d.side i))
    (h : Floer.V4.ComponentLimit P X ds d φ π) :
    Floer.V4.ComponentLimit P X ds e (fun k ↦ f.trans (φ k)) π := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro i
    have hdep : f.invFun (d.puncture (π i)) = e.puncture (π i) := by
      rw [← hp (π i)]
      exact f.inverse.1 (puncture_closed e (π i))
    have hclosed : Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture i)) atTop
        (𝓝[closedDisc] (d.puncture (π i))) :=
      tendsto_nhdsWithin_iff.mpr ⟨h.2.2.1 i,
        Eventually.of_forall fun k ↦ (φ k).mapsTo_closed_inv (puncture_closed (ds k) i)⟩
    have ht := (f.continuous_inv _ (puncture_closed d (π i))).tendsto.comp hclosed
    simpa only [DiscAutomorphism.trans, Function.comp_def, hdep] using ht
  · intro i z hz
    exact h.2.2.2 i (f.toFun z) (hs i hz)

/-- Transport compact-uniform collapse through two fixed component coordinate
changes. Uniform continuity on the entire closed disc includes the limiting
boundary point. -/
theorem tendstoUniformlyOn_changeRepresentatives {S S' : Set ℂ}
    (f g : DiscAutomorphism) (hf : MapsTo f.toFun S' S) (hS' : S' ⊆ closedDisc)
    (A : ℕ → ℂ → ℂ) (hA : ∀ k, MapsTo (A k) closedDisc closedDisc) {w : ℂ}
    (hw : w ∈ closedDisc)
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ S → TendstoUniformlyOn A (fun _ ↦ w) atTop K)
    (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ S') :
    TendstoUniformlyOn (fun k z ↦ g.invFun (A k (f.toFun z))) (fun _ ↦ g.invFun w) atTop K := by
  have hclosed : IsCompact closedDisc := isCompact_closedBall 0 1
  have hg : UniformContinuousOn g.invFun closedDisc := hclosed.uniformContinuousOn_of_continuous g.continuous_inv
  have hC : IsCompact (f.toFun '' K) := hK.image_of_continuousOn (f.continuous.mono (hKS.trans hS'))
  have hsub : f.toFun '' K ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hf (hKS hz)
  have himage : ∀ᶠ k in atTop, ∀ z ∈ f.toFun '' K, A k z ∈ closedDisc := Eventually.of_forall <| by
    intro k z hz
    rcases hz with ⟨z, hz, rfl⟩
    exact hA k (f.mapsTo_closed (hS' (hKS hz)))
  have hout := UniformContinuousOn.comp_tendstoUniformlyOn_eventually himage (fun _ _ ↦ hw) hg
    (h _ hC hsub)
  exact (hout.comp f.toFun).mono (fun z hz ↦ mem_image_of_mem _ hz)

end JainFirst.NativeInterface.V2
