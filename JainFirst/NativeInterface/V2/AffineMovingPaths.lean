module

public import JainFirst.NativeInterface.V2.AffineMovingEdgeData
public import JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The directed path uses the same parent flags after replacing all domains.
Its actual path coordinate and dilation then converge by the corresponding
finite-coordinate and dilation limits on each edge of that path.
-/

open Filter
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

namespace DownPath

variable {a w : Fin (T.edges + 1)}

/-- Transport the actual path along replacement of the component domains. -/
def withDomains (P : T.DownPath a w) (d : ∀ v, Domain (T.arity v)) :
    (T.withComponentDomains d).DownPath a w := by
  induction P with
  | nil v => exact DownPath.nil (T := T.withComponentDomains d) v
  | cons e he _ ih => exact DownPath.cons (T := T.withComponentDomains d) e he ih

theorem withDomains_coordinate_tendsto (P : T.DownPath a w) (hT : T.Valid)
    (d : ℕ → ∀ v, Domain (T.arity v)) (r : ℕ → Fin T.edges → ℝ) (p : Fin T.edges → ℝ)
    (hd : ∀ v i, Tendsto (fun k ↦ finiteCoordinate (d k v) i) atTop
      (𝓝 (finiteCoordinate (T.domain v) i)))
    (hs : ∀ e, Tendsto (fun k ↦ (T.withComponentDomains (d k)).edgeDilation
      (withComponentDomains_valid hT (d k)) (r k) e) atTop (𝓝 (T.edgeDilation hT p e)))
    (x : ℕ → ℝ) (x₀ : ℝ) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k ↦ (P.withDomains (d k)).coordinate (withComponentDomains_valid hT (d k)) (r k) (x k))
      atTop (𝓝 (P.coordinate hT p x₀)) := by
  induction P with
  | nil _ => exact hx
  | cons e he P ih =>
    let j : Fin (T.arity e.succ) := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 e.succ)⟩
    exact (hd (T.parent e) (T.slot e)).add ((hs e).mul (ih.sub (hd e.succ j)))

theorem withDomains_dilation_tendsto (P : T.DownPath a w) (hT : T.Valid)
    (d : ℕ → ∀ v, Domain (T.arity v)) (r : ℕ → Fin T.edges → ℝ) (p : Fin T.edges → ℝ)
    (hs : ∀ e, Tendsto (fun k ↦ (T.withComponentDomains (d k)).edgeDilation
      (withComponentDomains_valid hT (d k)) (r k) e) atTop (𝓝 (T.edgeDilation hT p e))) :
    Tendsto (fun k ↦ (P.withDomains (d k)).dilation (withComponentDomains_valid hT (d k)) (r k))
      atTop (𝓝 (P.dilation hT p)) := by
  induction P with
  | nil _ =>
    change Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)
    exact tendsto_const_nhds
  | cons e he P ih => exact (hs e).mul ih

end DownPath

private theorem affineBody_finiteCoordinate_tendsto (T : DomainTree O) (hT : T.Valid)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (p : SewingParameters T.edges T.bodyCount)
    (hlim : Tendsto seq atTop (𝓝 p)) (v : Fin (T.edges + 1)) (i : Fin (T.arity v)) :
    Tendsto (fun k ↦ finiteCoordinate (T.bodyDomains hT (seq k).2 v) i) atTop
      (𝓝 (finiteCoordinate (T.bodyDomains hT p.2 v) i)) := by
  have h : Continuous (fun q : SewingParameters T.edges T.bodyCount ↦
      finiteCoordinate (T.bodyDomains hT q.2 v) i) :=
    (continuous_finiteCoordinate i).comp ((T.bodyDomains_continuous hT v).comp continuous_snd)
  exact h.continuousAt.tendsto.comp hlim

end JainFirst.NativeInterface.V2.DomainTree

