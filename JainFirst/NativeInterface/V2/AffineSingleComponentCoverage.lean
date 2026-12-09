module

public import JainFirst.NativeInterface.V2.SingleComponentExactRecovery
import all JainFirst.NativeInterface.V2.SingleComponentExactRecovery
import all JainFirst.NativeInterface.V2.SingleComponentSelectedParameters
import all JainFirst.NativeInterface.V2.SingleComponentGaugeReadback
import all JainFirst.NativeInterface.V2.SingleComponentRecoveredBody
import all JainFirst.NativeInterface.V2.SingleComponentTreeLabels
import all JainFirst.NativeInterface.V2.SingleComponentTree
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-! Any actual stable one-component witness is covered by the selected
harmonic atlas, in the topology of its observed component. -/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer DomainTree SingleComponentRecovery

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem reindex_component_coverage {O : Type} {q b a a' m m' : ℕ}
    (ha : a = a') (hm : m = m')
    (X : Fin (a'+1) → O) (Y : Fin (m'+1) → O)
    (ds : ℕ → Domain a') (d : Domain m') (d₀ : Domain m)
    (φ ψ : ℕ → DiscAutomorphism) (C : SewingPatch O q b a m)
    (params : ℕ → SewingParameters q b)
    (hC : C ∈ affineNormalizedCenteredAtlas O q b a m)
    (hX : ∀ i, C.parentLabels i = X (Fin.cast (congrArg (·+1) ha) i))
    (hY : ∀ i, C.componentLabels i = Y (Fin.cast (congrArg (·+1) hm) i))
    (hP : ∀ᶠ k in atTop, SewingPositive (params k) ∧ HEq (C.parentDomain (params k)) (ds k))
    (hD : HEq d₀ d)
    (hB : Tendsto (fun k ↦ C.componentDomain (params k)) atTop (𝓝 d₀))
    (hK : ∀ K : Set ℂ, IsCompact K → K ⊆ d.surface →
      (∀ᶠ k in atTop, ∀ z ∈ K,
        (params k,z) ∈ C.region ∧ C.embed (params k) z = (ψ k).toFun z) ∧
      ∀ r : ℕ, TendstoUniformlyOn
        (fun k ↦ iteratedFDerivWithin ℝ r ((φ k).invFun ∘ (ψ k).toFun) d.surface)
        (iteratedFDerivWithin ℝ r (id : ℂ → ℂ) d.surface) atTop K) :
    ∃ C' : SewingPatch O q b a' m',
      C' ∈ affineNormalizedCenteredAtlas O q b a' m' ∧
      C'.parentLabels = X ∧ C'.componentLabels = Y ∧
      (∀ᶠ k in atTop, SewingPositive (params k) ∧ C'.parentDomain (params k) = ds k) ∧
      Tendsto (fun k ↦ C'.componentDomain (params k)) atTop (𝓝 d) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ d.surface →
        (∀ᶠ k in atTop, ∀ z ∈ K,
          (params k,z) ∈ C'.region ∧ C'.embed (params k) z = (ψ k).toFun z) ∧
        ∀ r : ℕ, TendstoUniformlyOn
          (fun k ↦ iteratedFDerivWithin ℝ r ((φ k).invFun ∘ (ψ k).toFun) d.surface)
          (iteratedFDerivWithin ℝ r (id : ℂ → ℂ) d.surface) atTop K := by
  subst a'
  subst m'
  have hD' : d₀ = d := eq_of_heq hD
  subst d₀
  exact ⟨C,hC,funext hX,funext hY,hP.mono (fun _ h ↦ ⟨h.1,eq_of_heq h.2⟩),hB,hK⟩

/-- The actual selected atlas covers every stable single-component witness,
retaining its labels, exact positive parent on a tail, and relative jets. -/
theorem affineNormalizedCenteredAtlas_recoversComponent {O : Type} {n m : ℕ} (hm : 1 ≤ m)
    (X : Fin (n+2) → O) (Y : Fin (m+2) → O) (ds : ℕ → Domain (n+1)) (d : Domain (m+1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n+2) → Fin (m+2))
    (hφ : V4.ComponentLimit X Y ds d φ π)
    (hds : ∀ k, ds k ∈ NormalizedDomain (n+1)) :
    ∃ (q b : ℕ) (C : SewingPatch O q b (n+1) (m+1))
      (params : ℕ → SewingParameters q b) (ψ : ℕ → DiscAutomorphism),
      C ∈ affineNormalizedCenteredAtlas O q b (n+1) (m+1) ∧
      C.parentLabels = X ∧ C.componentLabels = Y ∧
      (∀ᶠ k in atTop, SewingPositive (params k) ∧ C.parentDomain (params k) = ds k) ∧
      Tendsto (fun k ↦ C.componentDomain (params k)) atTop (𝓝 d) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ d.surface →
        (∀ᶠ k in atTop, ∀ z ∈ K,
          (params k,z) ∈ C.region ∧ C.embed (params k) z = (ψ k).toFun z) ∧
        ∀ r : ℕ, TendstoUniformlyOn
          (fun k ↦ iteratedFDerivWithin ℝ r ((φ k).invFun ∘ (ψ k).toFun) d.surface)
          (iteratedFDerivWithin ℝ r (id : ℂ → ℂ) d.surface) atTop K := by
  let L := layout hm hφ
  let T := tree hm hφ
  let v := L.center
  let hT := valid hm hφ
  let ha := parentArity hm hφ
  let hc := centerArity hm hφ
  let C := T.affineNormalizedCenteredSewingPatch hT v
  let p := measuredCenteredParameters hm hφ
  let ψ := calibratedGauge hm hφ
  have hC : C ∈ affineNormalizedCenteredAtlas O T.edges T.bodyCount T.sewnArity (T.arity v) :=
    ⟨T,hT,v,rfl,rfl,rfl,rfl,HEq.rfl⟩
  obtain ⟨hLeft,hRight⟩ := componentLimit_blockEndLabels hm hφ
  have hX (i : Fin (T.sewnArity+1)) : C.parentLabels i = X (Fin.cast (congrArg (·+1) ha) i) :=
    L.observedTree_parentLabels X Y d hT hLeft hRight i
  have hY (i : Fin (T.arity v+1)) : C.componentLabels i = Y (Fin.cast (congrArg (·+1) hc) i) :=
    L.observedTree_center_labels X Y d i
  have hP : ∀ᶠ k in atTop, SewingPositive (p k) ∧ HEq (C.parentDomain (p k)) (ds k) := by
    filter_upwards [measured_parameters_eventually hm hφ hds] with k hk
    obtain ⟨hp,hq,hCompress,hParent,hSmall⟩ := hk
    have hE : C.parentDomain (p k) = typedParent hm hφ k := by
      rw [T.affineNormalizedCenteredSewingPatch_parent hT v (p k),hCompress]
      exact hParent
    exact ⟨hp,(heq_of_eq hE).trans (typedParent_heq hm hφ k)⟩
  have hB := measured_componentDomain_tendsto hm hφ hds
  have hK (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ d.surface) :=
    And.intro (measured_compact_region hm hφ hds K hK hKS)
      (calibratedGauge_tendsto_jets hm hφ K hK hKS)
  obtain ⟨C',hC',hX',hY',hP',hB',hK'⟩ :=
    reindex_component_coverage ha hc X Y ds d (T.domain v) φ ψ C p hC hX hY hP
      (centerDomain_heq hm hφ) hB hK
  exact ⟨T.edges,T.bodyCount,C',p,ψ,hC',hX',hY',hP',hB',hK'⟩

/-- Both the actual positive coordinates and the single-component recovery
clause hold on the same prepared harmonic affine atlas. -/
theorem affineNormalizedCenteredAtlas_coordinateRealization (O : Type) :
    PlumbingCoordinateRealization (affineNormalizedCenteredAtlas O) :=
  ⟨affineNormalizedCenteredAtlas_exactCoordinates O,
    fun _ _ _ hm ↦ affineNormalizedCenteredAtlas_recoversComponent hm⟩

end JainFirst.NativeInterface.V2
