module

public import JainFirst.NativeInterface.V2.AffineFibreRelativeLimits
public import JainFirst.NativeInterface.V2.AffineTreeMarks
import all JainFirst.NativeInterface.V2.AffineFibreRelativeLimits
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Exact nodal gauges at a mixed affine corner

The origin of each surviving fibre fixes its limiting coordinate. Uniform
convergence within each fibre and collapse across the retained original edge
give the two exact node limits.
-/

open Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

/-- Use the origin of the limiting fibre to express fully sewn points in its
actual limiting affine representative. -/
@[expose] def affineCornerGauge (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p q : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (hq : ∀ e, 0 ≤ q.1 e)
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1)) : DiscAutomorphism :=
  let A := T.affineContract hT p hp
  let B := T.affineContract hT q hq
  let w := A.contraction.origin v
  (A.gauge w).symm.trans (B.gauge w)

private theorem closedDisc_comp_uniform {K : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (G : ℕ → DiscAutomorphism) (g : DiscAutomorphism)
    (hF : ∀ k, MapsTo (F k) K closedDisc) (hf : MapsTo f K closedDisc)
    (h : TendstoUniformlyOn F f atTop K)
    (hg : TendstoUniformlyOn (fun k ↦ (G k).toFun) g.toFun atTop closedDisc) :
    TendstoUniformlyOn (fun k z ↦ (G k).toFun (F k z)) (g.toFun ∘ f) atTop K := by
  have hC : IsCompact closedDisc := isCompact_closedBall 0 1
  have hU := Metric.uniformContinuousOn_iff.1 (hC.uniformContinuousOn_of_continuous g.continuous)
  rw [Metric.tendstoUniformlyOn_iff] at ⊢ h hg
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := hU (ε / 2) (half_pos hε)
  filter_upwards [h δ hδ, hg (ε / 2) (half_pos hε)] with k hk hkg
  intro z hz
  have h1 := hc (f z) (hf hz) (F k z) (hF k hz) (hk z hz)
  have h2 := hkg (F k z) (hF k hz)
  exact (dist_triangle (g.toFun (f z)) (g.toFun (F k z)) ((G k).toFun (F k z))).trans_lt
    (by linarith)

private theorem uniform_const_map (f : ℂ → ℂ) :
    TendstoUniformlyOn (fun _ : ℕ ↦ f) f atTop closedDisc := by
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε

private theorem pullback_compact (d : PolygonDomain n) {K : Set ℂ} (hK : IsCompact K)
    (F : ℕ → DiscAutomorphism) (f : DiscAutomorphism)
    (h : TendstoUniformlyOn (fun k ↦ (F k).toFun) f.toFun atTop closedDisc)
    (hKD : K ⊆ closedDisc) (hf : MapsTo f.toFun K d.surface) :
    ∃ S : Set ℂ, IsCompact S ∧ S ⊆ d.surface ∧ ∀ᶠ k in atTop, MapsTo (F k).toFun K S := by
  let B := f.toFun '' K
  have hB : IsCompact B := hK.image_of_continuousOn (f.continuous.mono hKD)
  have hMarks : IsClosed (range d.puncture) := (finite_range _).isClosed
  have hsub : B ⊆ (range d.puncture)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hf hx).2
  obtain ⟨δ, hδ, hδB⟩ := hB.exists_cthickening_subset_open hMarks.isOpen_compl hsub
  let S := closedDisc ∩ cthickening δ B
  have hC : IsCompact closedDisc := isCompact_closedBall 0 1
  refine ⟨S, hC.inter_right isClosed_cthickening, fun z hz ↦ ⟨hz.1, hδB hz.2⟩, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at h
  filter_upwards [h δ hδ] with k hk
  intro z hz
  refine ⟨(F k).mapsTo_closed (hKD hz), ?_⟩
  exact mem_cthickening_of_dist_le ((F k).toFun z) (f.toFun z) δ B
    (mem_image_of_mem _ hz) (by rw [dist_comm]; exact (hk z (hKD hz)).le)

private theorem uniform_collapse_comp {S K : Set ℂ} {L : ℕ → ℂ → ℂ} {a : ℂ}
    (h : TendstoUniformlyOn L (fun _ ↦ a) atTop S)
    (F : ℕ → ℂ → ℂ) (hF : ∀ᶠ k in atTop, MapsTo (F k) K S) :
    TendstoUniformlyOn (fun k z ↦ L k (F k z)) (fun _ ↦ a) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at ⊢ h
  intro ε hε
  filter_upwards [h ε hε, hF] with k hk hs
  exact fun z hz ↦ hk _ (hs hz)

set_option maxHeartbeats 2000000 in
/-- Every retained node of the actual affine fibre tree has both conformal
collapses to its marked parent input and child output. The same gauges work
for every retained edge and every compact subset. -/
theorem affineContract_retainedNodeLimits (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (seq : ℕ → SewingParameters T.edges b)
    (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p)) :
    let A := T.affineContract hT p hp
    let U := A.contraction.tree
    let φ (v : Fin (U.edges + 1)) (k : ℕ) := T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v
    ∀ e, (∀ K : Set ℂ, IsCompact K → K ⊆ (U.domain e.succ).surface →
      TendstoUniformlyOn (fun k z ↦ (φ (U.parent e) k).invFun ((φ e.succ k).toFun z))
        (fun _ ↦ (U.domain (U.parent e)).puncture (U.slot e).succ) atTop K) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ (U.domain (U.parent e)).surface →
        TendstoUniformlyOn (fun k z ↦ (φ e.succ k).invFun ((φ (U.parent e) k).toFun z))
          (fun _ ↦ (U.domain e.succ).puncture 0) atTop K) := by
  dsimp only
  let A := T.affineContract hT p hp
  let U := A.contraction.tree
  let G₀ := A.gauge
  let G (k : ℕ) := (T.affineContract hT (seq k) (fun e ↦ (hseq k e).le)).gauge
  intro e
  let a := (A.contraction.retained e).val
  let u := A.contraction.origin (U.parent e)
  let w := A.contraction.origin e.succ
  let v := T.parent a
  have hw : w = a.succ := A.contraction.origin_succ e
  have hu : A.contraction.vertex u = U.parent e := A.contraction.vertex_origin _
  have hv : A.contraction.vertex v = U.parent e := A.contraction.parent e
  have hw' : A.contraction.vertex w = e.succ := A.contraction.vertex_origin _
  let R (k : ℕ) := relativeGauge (G k) u v
  let R₀ := relativeGauge G₀ u v
  let L (k : ℕ) := relativeGauge (G k) v w
  let c := T.inputPoint (T.nodalInput a)
  let o := (T.domain w).puncture 0
  have hc : c ∈ closedDisc := sphere_subset_closedBall ((T.domain v).puncture_mem_discBoundary _)
  have ho : o ∈ closedDisc := sphere_subset_closedBall ((T.domain w).puncture_mem_discBoundary _)
  have hR : TendstoUniformlyOn (fun k ↦ (R k).toFun) R₀.toFun atTop closedDisc :=
    T.affineContract_relativeGauge_fibre_uniform hT seq p hseq hp hlim u v (hu.trans hv.symm)
  have hL := T.affineContract_relative_collapse hT seq p hseq hlim a (A.contraction.retained e).property
  change
    (∀ K : Set ℂ, IsCompact K → K ⊆ (T.domain a.succ).surface →
      TendstoUniformlyOn (fun k ↦ (relativeGauge (G k) v a.succ).toFun) (fun _ ↦ c) atTop K) ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ (T.domain v).surface →
      TendstoUniformlyOn (fun k ↦ (relativeGauge (G k) v a.succ).invFun)
        (fun _ ↦ (T.domain a.succ).puncture 0) atTop K) at hL
  rw [← hw] at hL
  have hPoint : (G₀ v).toFun c = (U.domain (U.parent e)).puncture (U.slot e).succ := by
    have H := A.inputPoint_eq (keptNodalInput hT (A.contraction.retained e))
    rw [A.contraction.input_nodal e] at H
    exact H
  have hOutput : (G₀ w).toFun o = (U.domain e.succ).puncture 0 := by
    have H := A.outputPoint_eq w
    rw [hw'] at H
    exact H
  have hforward (k : ℕ) : EqOn ((R k).toFun ∘ (L k).toFun)
      (relativeGauge (G k) u w).toFun closedDisc := relativeGauge_comp (G k) u v w
  have hbackward (k : ℕ) : EqOn ((L k).invFun ∘ (R k).invFun)
      (relativeGauge (G k) u w).invFun closedDisc := relativeGauge_comp (G k) w v u
  constructor
  · intro K hK hKS
    let S := (G₀ w).invFun '' K
    have hKD : K ⊆ closedDisc := fun z hz ↦ (hKS hz).1
    have hS : IsCompact S := hK.image_of_continuousOn ((G₀ w).continuous_inv.mono hKD)
    have hSS : S ⊆ (T.domain w).surface := by
      rintro _ ⟨z,hz,rfl⟩
      have h := hKS hz
      rw [← hw'] at h
      exact T.affineContract_inverse_maps_surface hT p hp w h
    have h := ((hL.1 S hS hSS).comp (G₀ w).invFun).mono
      (fun z hz ↦ mem_image_of_mem _ hz : K ⊆ (G₀ w).invFun ⁻¹' S)
    let F (k : ℕ) (z : ℂ) := (L k).toFun ((G₀ w).invFun z)
    have hF (k : ℕ) : MapsTo (F k) K closedDisc :=
      fun z hz ↦ (L k).mapsTo_closed ((G₀ w).mapsTo_closed_inv (hKD hz))
    have H := closedDisc_comp_uniform R R₀ hF (fun _ _ ↦ hc) h hR
    have H' := closedDisc_comp_uniform (fun _ ↦ G₀ u) (G₀ u)
      (fun k z hz ↦ (R k).mapsTo_closed (hF k hz)) (fun _ _ ↦ R₀.mapsTo_closed hc)
      H (uniform_const_map (G₀ u).toFun)
    refine (H'.congr (Eventually.of_forall fun k z hz ↦ ?_)).congr_right (fun z hz ↦ ?_)
    · change (G₀ u).toFun ((R k).toFun ((L k).toFun ((G₀ w).invFun z))) =
        (G₀ u).toFun ((G k u).invFun ((G k w).toFun ((G₀ w).invFun z)))
      exact congrArg (G₀ u).toFun (hforward k ((G₀ w).mapsTo_closed_inv (hKD hz)))
    · change (G₀ u).toFun ((G₀ u).invFun ((G₀ v).toFun c)) = _
      rw [(G₀ u).inverse.2 ((G₀ v).mapsTo_closed hc), hPoint]
  · intro K hK hKS
    let B (k : ℕ) := (G₀ u).symm.trans (R k).symm
    let B₀ := (G₀ u).symm.trans R₀.symm
    have hB : TendstoUniformlyOn (fun k ↦ (B k).toFun) B₀.toFun atTop closedDisc :=
      DiscAutomorphism.trans_toFun_uniform (uniform_const_map (G₀ u).invFun)
        (DiscAutomorphism.invFun_uniform_of_toFun_uniform _ R₀ hR)
    have hKD : K ⊆ closedDisc := fun z hz ↦ (hKS hz).1
    have hBS : MapsTo B₀.toFun K (T.domain v).surface := by
      intro z hz
      change (G₀ v).invFun ((G₀ u).toFun ((G₀ u).invFun z)) ∈ _
      rw [(G₀ u).inverse.2 (hKD hz)]
      have h := hKS hz
      rw [← hv] at h
      exact T.affineContract_inverse_maps_surface hT p hp v h
    obtain ⟨S,hS,hSS,hBK⟩ := pullback_compact (T.domain v) hK B B₀ hB hKD hBS
    have H := uniform_collapse_comp (hL.2 S hS hSS) (fun k ↦ (B k).toFun) hBK
    have H' := closedDisc_comp_uniform (fun _ ↦ G₀ w) (G₀ w)
      (fun k z hz ↦ (L k).mapsTo_closed_inv ((B k).mapsTo_closed (hKD hz)))
      (fun _ _ ↦ ho) H (uniform_const_map (G₀ w).toFun)
    refine (H'.congr (Eventually.of_forall fun k z hz ↦ ?_)).congr_right (fun _ _ ↦ hOutput)
    change (G₀ w).toFun ((L k).invFun ((R k).invFun ((G₀ u).invFun z))) =
      (G₀ w).toFun ((G k w).invFun ((G k u).toFun ((G₀ u).invFun z)))
    exact congrArg (G₀ w).toFun (hbackward k ((G₀ u).mapsTo_closed_inv (hKD hz)))

end JainFirst.NativeInterface.V2.DomainTree

