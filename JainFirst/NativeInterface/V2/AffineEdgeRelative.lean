module

public import JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
public import JainFirst.NativeInterface.V2.DegeneratingBoundaryAffine
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.DegeneratingBoundaryAffine
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.StableExtraction3Automorphisms
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Relative gauges on arbitrary original tree edges

A later splice applies the same postcomposition to a parent and child
already in the same fibre. Before the selected edge is sewn, a splice
at a greater edge preserves both original output frames and the node
centre. The relative map therefore has the actual one-edge affine form.
-/

open Complex Filter Function Metric Set TauCeti
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O} {hT : T.Valid}

/-- First input in the output frame of a stable component. -/
def firstFiniteCoordinate (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) : ℝ :=
  finiteCoordinate (T.domain v) ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 v)⟩

private theorem outputFrame_toFun_eq {n : ℕ} (d : Domain n) (z : ℂ) :
    (outputFrame d).toFun z = (d.puncture 0)⁻¹ * z := by
  unfold outputFrame DiscAutomorphism.symm StableExtraction.rotationDisc
  rfl

private theorem outputFrame_invFun_eq {n : ℕ} (d : Domain n) (z : ℂ) :
    (outputFrame d).invFun z = (d.puncture 0) * z := by
  unfold outputFrame DiscAutomorphism.symm StableExtraction.rotationDisc
  rfl

private theorem inverse_eqOn_of_forward_eqOn (f g : DiscAutomorphism)
    (H : EqOn f.toFun g.toFun closedDisc) : EqOn f.invFun g.invFun closedDisc := by
  intro z hz
  have hw := f.mapsTo_closed_inv hz
  have h := H hw
  rw [f.inverse.2 hz] at h
  have h' := congrArg g.invFun h
  rw [g.inverse.1 hw] at h'
  exact h'.symm

private theorem realBoundaryPoint_injective : Injective realBoundaryPoint := by
  intro a b h
  apply Complex.ofReal_injective
  apply bijOn_sub_I_div_add_I_im_nonneg.injOn (show 0 ≤ (a : ℂ).im by simp)
    (show 0 ≤ (b : ℂ).im by simp)
  exact h

private theorem finiteCoordinate_eq_of_heq {n m : ℕ} (h : n = m) {d : Domain n} {e : Domain m}
    (hd : HEq d e) {i : Fin n} {j : Fin m} (hi : i.val = j.val) :
    finiteCoordinate d i = finiteCoordinate e j := by
  subst m
  rw [eq_of_heq hd, Fin.ext hi]

private theorem single_frame (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (v : Fin (T.edges + 1)) (hv : v ≠ a.succ) (z : ℂ) :
    let A := singleAffineContraction T hT a r hr hr'
    (outputFrame (A.contraction.tree.domain (A.contraction.vertex v))).toFun ((A.gauge v).toFun z) =
      (outputFrame (T.domain v)).toFun z := by
  let A := singleAffineContraction T hT a r hr hr'
  let w := A.contraction.vertex v
  let U := A.contraction.tree
  change (outputFrame (U.domain w)).toFun ((A.gauge v).toFun z) = (outputFrame (T.domain v)).toFun z
  have hOut := A.outputPoint_eq v
  by_cases hp : v = T.parent a
  · have hG : A.gauge v = outputFrame (T.domain v) := by
      change sewnGauge hT a r hr v = _
      unfold sewnGauge
      rw [ite_eq_right hv, ite_eq_left hp, hp]
    rw [hG, outputFrame_output] at hOut
    rw [hG, outputFrame_toFun_eq, ← hOut, inv_one, one_mul]
  · have hG : A.gauge v = DiscAutomorphism.refl := by
      change sewnGauge hT a r hr v = _
      unfold sewnGauge
      rw [ite_eq_right hv, ite_eq_right hp]
    rw [hG] at hOut
    change (T.domain v).puncture 0 = (U.domain w).puncture 0 at hOut
    rw [hG, outputFrame_toFun_eq, ← hOut, outputFrame_toFun_eq]
    rfl

private theorem single_first_coordinate (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (v : Fin (T.edges + 1)) (hv : v ≠ a.succ) :
    let A := singleAffineContraction T hT a r hr hr'
    firstFiniteCoordinate A.contraction.tree A.contraction.valid (A.contraction.vertex v) =
      firstFiniteCoordinate T hT v := by
  let A := singleAffineContraction T hT a r hr hr'
  let U := A.contraction.tree
  let w := A.contraction.vertex v
  let D := sewnDomain hT a r hr hr'
  have hRetained : (retainedVertices a w).val = v := by
    change (retainedVertices a (contractVertex hT a v)).val = v
    rw [retainedVertices_contractVertex, ite_eq_right hv]
  change firstFiniteCoordinate U A.contraction.valid w = firstFiniteCoordinate T hT v
  by_cases hp : v = T.parent a
  · have hM : (retainedVertices a w).val = T.parent a := hRetained.trans hp
    have har : U.arity w = mergedArity a := ite_eq_left hM
    have hD : HEq (U.domain w) D := contractEdge_domain_at_merge hT a D w hM
    have hz : 0 < mergedArity a := by
      rw [← har]
      exact lt_of_lt_of_le (by decide : 0 < 2) (A.contraction.valid.1 w)
    let i : Fin (mergedArity a) := ⟨0, hz⟩
    have h1 : firstFiniteCoordinate U A.contraction.valid w = finiteCoordinate D i :=
      finiteCoordinate_eq_of_heq har hD rfl
    have h2 : finiteCoordinate D i = firstFiniteCoordinate T hT (T.parent a) :=
      finiteCoordinate_merged_first (T.domain (T.parent a)) (T.domain a.succ) (T.slot a)
        (childArity_pos hT a) r hr hr' rfl rfl
    exact h1.trans (h2.trans (congrArg (firstFiniteCoordinate T hT) hp.symm))
  · have hne : (retainedVertices a w).val ≠ T.parent a := hRetained ▸ hp
    have har : U.arity w = T.arity v := by
      change contractedArity a w = T.arity v
      unfold contractedArity
      rw [ite_eq_right hne, hRetained]
    have hD : HEq (U.domain w) (T.domain v) := by
      change HEq (contractedDomain a D w) (T.domain v)
      unfold contractedDomain
      split
      · rename_i hbad
        exact (hne hbad).elim
      · exact (mpr_heq_of_sort_eq _ _).trans (dependent_apply_heq T.domain hRetained)
    exact finiteCoordinate_eq_of_heq har hD rfl

private theorem single_node_coordinate (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (f : Fin (T.edges - 1))
    (hv : T.parent (retainedEdges a f).val ≠ a.succ) :
    let A := singleAffineContraction T hT a r hr hr'
    let U := A.contraction.tree
    finiteCoordinate (U.domain (U.parent f)) (U.slot f) =
      finiteCoordinate (T.domain (T.parent (retainedEdges a f).val)) (T.slot (retainedEdges a f).val) := by
  let A := singleAffineContraction T hT a r hr hr'
  let U := A.contraction.tree
  let e := (retainedEdges a f).val
  let v := T.parent e
  have hP : A.contraction.vertex v = U.parent f := A.contraction.parent f
  let x := keptNodalInput hT (A.contraction.retained f)
  have hI := A.inputPoint_eq x
  change (A.gauge v).toFun (T.inputPoint (T.nodalInput e)) = U.inputPoint (A.contraction.inputs x) at hI
  have hN : A.contraction.inputs x = U.nodalInput f := A.contraction.input_nodal f
  rw [hN] at hI
  have hF := single_frame hT a r hr hr' v hv (T.inputPoint (T.nodalInput e))
  change (outputFrame (U.domain (A.contraction.vertex v))).toFun
    ((A.gauge v).toFun (T.inputPoint (T.nodalInput e))) =
      (outputFrame (T.domain v)).toFun (T.inputPoint (T.nodalInput e)) at hF
  rw [hP, hI] at hF
  change (outputFrame (U.domain (U.parent f))).toFun
    ((U.domain (U.parent f)).puncture (U.slot f).succ) =
      (outputFrame (T.domain v)).toFun ((T.domain v).puncture (T.slot e).succ) at hF
  rw [outputFrame_input, outputFrame_input] at hF
  exact realBoundaryPoint_injective hF

private theorem childScale_le (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) :
    (childAffine d e a hc r hr).scale ≤ 2 * r := by
  rw [childAffine_scale_eq]
  have hg := inputGap_pos d a
  have hw := inputWidth_nonneg e hc
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hg hw)).2
  nlinarith [mul_nonneg hr.le hw]

private theorem affineBounded_relative (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 < p e) (hF : T.edges ≤ fuel) (e : Fin T.edges) :
    let G := (affineBounded fuel T hT p (fun e ↦ (hp e).le) hF).gauge
    let a := T.firstFiniteCoordinate hT e.succ
    let b := finiteCoordinate (T.domain (T.parent e)) (T.slot e)
    ∃ s : ℝ, ∃ hs : 0 < s, s ≤ 2 * oneNodeScale (p e) ∧
      EqOn ((G (T.parent e)).invFun ∘ (G e.succ).toFun)
        ((outputFrame (T.domain (T.parent e))).invFun ∘
          (BoundaryAffine.between s a b hs).gauge.toFun ∘ (outputFrame (T.domain e.succ)).toFun) closedDisc := by
  dsimp only
  induction fuel generalizing T with
  | zero =>
    have he := e.isLt
    omega
  | succ fuel ih =>
    have hn : 0 < T.edges := Nat.zero_lt_of_lt e.isLt
    let a := lastEdge T hn
    let r := oneNodeScale (p a)
    have hr : 0 < r := oneNodeScale_pos (hp a)
    have hr' : r < 1 / 2 := (oneNodeScale_lt _).trans (by norm_num)
    let A := singleAffineContraction T hT a r hr hr'
    let U := A.contraction.tree
    let q (f : Fin U.edges) := p (A.contraction.retained f).val
    have hq (f : Fin U.edges) : 0 < q f := hp _
    have hFuel : U.edges ≤ fuel := by
      change T.edges - 1 ≤ fuel
      omega
    let B := affineBounded fuel U A.contraction.valid q (fun f ↦ (hq f).le) hFuel
    have hGauge (v : Fin (T.edges + 1)) :
        (affineBounded (fuel + 1) T hT p (fun e ↦ (hp e).le) hF).gauge v =
          (A.gauge v).trans (B.gauge (A.contraction.vertex v)) :=
      affineBounded_pos_gauge fuel T hT p hp hF hn v
    by_cases he : e = a
    · subst e
      let F := childAffine (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr
      let s := F.scale
      have hs : 0 < s := F.scale_pos
      refine ⟨s, hs, childScale_le _ _ _ _ _ _, ?_⟩
      intro z hz
      have hv : A.contraction.vertex (T.parent a) = A.contraction.vertex a.succ :=
        (contractVertex_eq_iff hT a _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rw [Function.comp_apply, hGauge (T.parent a), hGauge a.succ]
      change (A.gauge (T.parent a)).invFun
          ((B.gauge (A.contraction.vertex (T.parent a))).invFun
            ((B.gauge (A.contraction.vertex a.succ)).toFun ((A.gauge a.succ).toFun z))) = _
      rw [hv, (B.gauge (A.contraction.vertex a.succ)).inverse.1 ((A.gauge a.succ).mapsTo_closed hz)]
      have hpA : A.gauge (T.parent a) = outputFrame (T.domain (T.parent a)) := by
        change sewnGauge hT a r hr (T.parent a) = _
        unfold sewnGauge
        rw [ite_eq_right (hT.2.1 a).ne, ite_eq_left rfl]
      have hcA : A.gauge a.succ = (outputFrame (T.domain a.succ)).trans
          (BoundaryAffine.between s (T.firstFiniteCoordinate hT a.succ)
            (finiteCoordinate (T.domain (T.parent a)) (T.slot a)) hs).gauge := by
        change sewnGauge hT a r hr a.succ = _
        unfold sewnGauge
        rw [ite_eq_left rfl]
        rfl
      rw [hpA, hcA]
      rfl
    · have hlt : e < a := lt_of_le_of_ne (lastEdge_is_max hn e) he
      have hEC : e.succ < a.succ := Fin.succ_lt_succ_iff.mpr hlt
      have hc : e.succ ≠ a.succ := hEC.ne
      have hpA : T.parent e ≠ a.succ := ((hT.2.1 e).trans hEC).ne
      let f := A.contraction.retained.symm ⟨e, he⟩
      have hf : (A.contraction.retained f).val = e :=
        congrArg Subtype.val (A.contraction.retained.apply_symm_apply ⟨e, he⟩)
      have hPar : A.contraction.vertex (T.parent e) = U.parent f := by
        have h := A.contraction.parent f
        rwa [hf] at h
      have hChild : A.contraction.vertex e.succ = f.succ := by
        have h := A.contraction.vertex_child f
        rwa [hf] at h
      obtain ⟨s, hs, hScale, hB⟩ := ih U A.contraction.valid q hq hFuel f
      have hUpper : s ≤ 2 * oneNodeScale (p e) := by
        change s ≤ 2 * oneNodeScale (p (A.contraction.retained f).val) at hScale
        rwa [hf] at hScale
      refine ⟨s, hs, hUpper, ?_⟩
      intro z hz
      have hNewSource : U.firstFiniteCoordinate A.contraction.valid f.succ = T.firstFiniteCoordinate hT e.succ := by
        have h := single_first_coordinate hT a r hr hr' e.succ hc
        change U.firstFiniteCoordinate A.contraction.valid (A.contraction.vertex e.succ) = _ at h
        rwa [hChild] at h
      have hNewTarget : finiteCoordinate (U.domain (U.parent f)) (U.slot f) =
          finiteCoordinate (T.domain (T.parent e)) (T.slot e) := by
        have hv : T.parent (retainedEdges a f).val ≠ a.succ := by
          change T.parent (A.contraction.retained f).val ≠ _
          rwa [hf]
        have h := single_node_coordinate hT a r hr hr' f hv
        change finiteCoordinate (U.domain (U.parent f)) (U.slot f) =
          finiteCoordinate (T.domain (T.parent (A.contraction.retained f).val))
            (T.slot (A.contraction.retained f).val) at h
        rwa [hf] at h
      have hFrameC : (outputFrame (U.domain f.succ)).toFun ((A.gauge e.succ).toFun z) =
          (outputFrame (T.domain e.succ)).toFun z := by
        have h := single_frame hT a r hr hr' e.succ hc z
        change (outputFrame (U.domain (A.contraction.vertex e.succ))).toFun ((A.gauge e.succ).toFun z) = _ at h
        rwa [hChild] at h
      have hEqP : EqOn ((A.gauge (T.parent e)).trans (outputFrame (U.domain (U.parent f)))).toFun
          (outputFrame (T.domain (T.parent e))).toFun closedDisc := by
        intro w _
        have h := single_frame hT a r hr hr' (T.parent e) hpA w
        change (outputFrame (U.domain (A.contraction.vertex (T.parent e)))).toFun
          ((A.gauge (T.parent e)).toFun w) = _ at h
        rwa [hPar] at h
      let F := (BoundaryAffine.between s (T.firstFiniteCoordinate hT e.succ)
        (finiteCoordinate (T.domain (T.parent e)) (T.slot e)) hs).gauge
      let w := F.toFun ((outputFrame (T.domain e.succ)).toFun z)
      have hw : w ∈ closedDisc := F.mapsTo_closed ((outputFrame (T.domain e.succ)).mapsTo_closed hz)
      have hMid := hB ((A.gauge e.succ).mapsTo_closed hz)
      change (B.gauge (U.parent f)).invFun ((B.gauge f.succ).toFun ((A.gauge e.succ).toFun z)) =
        (outputFrame (U.domain (U.parent f))).invFun
          ((BoundaryAffine.between s (U.firstFiniteCoordinate A.contraction.valid f.succ)
            (finiteCoordinate (U.domain (U.parent f)) (U.slot f)) hs).gauge.toFun
              ((outputFrame (U.domain f.succ)).toFun ((A.gauge e.succ).toFun z))) at hMid
      rw [hNewSource, hNewTarget, hFrameC] at hMid
      change _ = (outputFrame (U.domain (U.parent f))).invFun w at hMid
      rw [Function.comp_apply, hGauge (T.parent e), hGauge e.succ]
      change (A.gauge (T.parent e)).invFun
        ((B.gauge (A.contraction.vertex (T.parent e))).invFun
          ((B.gauge (A.contraction.vertex e.succ)).toFun ((A.gauge e.succ).toFun z))) =
        (outputFrame (T.domain (T.parent e))).invFun w
      rw [hPar, hChild, hMid]
      exact inverse_eqOn_of_forward_eqOn _ _ hEqP hw

/-- The exact relative rescaling of the original edge in the fully sewn domain. -/
theorem affineContract_relative (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (e : Fin T.edges) :
    let G := (T.affineContract hT p (fun e ↦ (hp e).le)).gauge
    let a := T.firstFiniteCoordinate hT e.succ
    let c := finiteCoordinate (T.domain (T.parent e)) (T.slot e)
    ∃ s : ℝ, ∃ hs : 0 < s, s ≤ 2 * oneNodeScale (p.1 e) ∧
      EqOn ((G (T.parent e)).invFun ∘ (G e.succ).toFun)
        ((outputFrame (T.domain (T.parent e))).invFun ∘
          (BoundaryAffine.between s a c hs).gauge.toFun ∘ (outputFrame (T.domain e.succ)).toFun) closedDisc :=
  affineBounded_relative T.edges T hT p.1 hp le_rfl e

private theorem outputFrame_toFun_continuous {n : ℕ} (d : Domain n) : Continuous (outputFrame d).toFun := by
  change Continuous (fun z : ℂ ↦ (d.puncture 0)⁻¹ * z)
  fun_prop

private theorem outputFrame_invFun_isometry {n : ℕ} (d : Domain n) : Isometry (outputFrame d).invFun := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [outputFrame_invFun_eq, dist_eq_norm, ← mul_sub, norm_mul, output_norm, one_mul]

private theorem outputFrame_on_surface {n : ℕ} {d : Domain n} {z : ℂ} (hz : z ∈ d.surface) :
    (outputFrame d).toFun z ∈ closedDisc ∧ (outputFrame d).toFun z ≠ 1 := by
  refine ⟨(outputFrame d).mapsTo_closed hz.1, ?_⟩
  intro he
  have h := congrArg (outputFrame d).invFun ((outputFrame_output d).trans he.symm)
  rw [(outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary 0)),
    (outputFrame d).inverse.1 hz.1] at h
  exact hz.2 ⟨0, h⟩

private theorem outputFrame_away_mark {n : ℕ} {d : Domain n} {z : ℂ}
    (hz : z ∈ d.surface) (i : Fin n) :
    (outputFrame d).toFun z ≠ realBoundaryPoint (finiteCoordinate d i) := by
  intro he
  rw [← outputFrame_input] at he
  have h := congrArg (outputFrame d).invFun he
  rw [(outputFrame d).inverse.1 hz.1,
    (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary i.succ))] at h
  exact hz.2 ⟨i.succ, h.symm⟩

/-- Every vanishing original edge has both compact-uniform neck limits, using the
actual gauges of the fully sewn recurrence. -/
theorem affineContract_relative_collapse (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (seq : ℕ → SewingParameters T.edges b) (p : SewingParameters T.edges b)
    (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (e : Fin T.edges) (hzero : p.1 e = 0) :
    let G (k : ℕ) := (T.affineContract hT (seq k) (fun f ↦ (hseq k f).le)).gauge
    (∀ K : Set ℂ, IsCompact K → K ⊆ (T.domain e.succ).surface →
      TendstoUniformlyOn (fun k z ↦ (G k (T.parent e)).invFun ((G k e.succ).toFun z))
        (fun _ ↦ (T.domain (T.parent e)).puncture (T.slot e).succ) atTop K) ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ (T.domain (T.parent e)).surface →
      TendstoUniformlyOn (fun k z ↦ (G k e.succ).invFun ((G k (T.parent e)).toFun z))
        (fun _ ↦ (T.domain e.succ).puncture 0) atTop K) := by
  let G (k : ℕ) := (T.affineContract hT (seq k) (fun f ↦ (hseq k f).le)).gauge
  let d := T.domain (T.parent e)
  let c := T.domain e.succ
  let O₁ := outputFrame d
  let O₂ := outputFrame c
  let x := T.firstFiniteCoordinate hT e.succ
  let y := finiteCoordinate d (T.slot e)
  choose s hs hbound hrel using fun k ↦ affineContract_relative T hT (seq k) (hseq k) e
  let A (k : ℕ) := (BoundaryAffine.between (s k) x y (hs k)).gauge
  have hr₀ : Tendsto (fun k ↦ (seq k).1 e) atTop (𝓝 0) := by
    have hc : Continuous (fun q : SewingParameters T.edges b ↦ q.1 e) :=
      (continuous_apply e).comp continuous_fst
    simpa only [Function.comp_def, hzero] using hc.continuousAt.tendsto.comp hlim
  have hScale₀ : Tendsto (fun k ↦ 2 * oneNodeScale ((seq k).1 e)) atTop (𝓝 0) := by
    simpa only [oneNodeScale_zero, mul_zero, Function.comp_def] using
      (contDiff_oneNodeScale.continuous.continuousAt.tendsto.comp hr₀).const_mul 2
  have hs₀ : Tendsto s atTop (𝓝 0) := squeeze_zero (fun k ↦ (hs k).le) hbound hScale₀
  have hrelInv (k : ℕ) : EqOn ((G k e.succ).invFun ∘ (G k (T.parent e)).toFun)
      (O₂.invFun ∘ (A k).invFun ∘ O₁.toFun) closedDisc := by
    exact inverse_eqOn_of_forward_eqOn
      ((G k e.succ).trans (G k (T.parent e)).symm) ((O₂.trans (A k)).trans O₁.symm) (hrel k)
  constructor
  · intro K hK hKS
    let S := O₂.toFun '' K
    have hC : IsCompact S := hK.image (outputFrame_toFun_continuous c)
    have hS : ∀ z ∈ S, z ∈ closedDisc ∧ z ≠ 1 := by
      rintro z ⟨w, hw, rfl⟩
      exact outputFrame_on_surface (hKS hw)
    have h := BoundaryAffine.between_forward_tendstoUniformlyOn s (fun _ ↦ x) (fun _ ↦ y) hs hs₀
      tendsto_const_nhds tendsto_const_nhds S hC hS
    have h' := (h.comp O₂.toFun).mono (fun _ hw ↦ mem_image_of_mem _ hw)
    have H := (outputFrame_invFun_isometry d).uniformContinuous.comp_tendstoUniformlyOn h'
    have hMark : O₁.invFun (realBoundaryPoint y) = d.puncture (T.slot e).succ := by
      change (outputFrame d).invFun (realBoundaryPoint (finiteCoordinate d (T.slot e))) = _
      rw [← outputFrame_input, (outputFrame d).inverse.1
        (sphere_subset_closedBall (d.puncture_mem_discBoundary _))]
    change TendstoUniformlyOn (fun k z ↦ O₁.invFun ((A k).toFun (O₂.toFun z)))
      (fun _ ↦ O₁.invFun (realBoundaryPoint y)) atTop K at H
    rw [hMark] at H
    exact H.congr (Eventually.of_forall fun k _ hz ↦ (hrel k (hKS hz).1).symm)
  · intro K hK hKS
    let S := O₁.toFun '' K
    have hC : IsCompact S := hK.image (outputFrame_toFun_continuous d)
    have hS : ∀ z ∈ S, z ∈ closedDisc ∧ z ≠ 1 ∧ z ≠ realBoundaryPoint y := by
      rintro z ⟨w, hw, rfl⟩
      have h := outputFrame_on_surface (hKS hw)
      exact ⟨h.1, h.2, outputFrame_away_mark (hKS hw) (T.slot e)⟩
    have h := BoundaryAffine.between_inverse_tendstoUniformlyOn s (fun _ ↦ x) (fun _ ↦ y) hs hs₀
      tendsto_const_nhds tendsto_const_nhds S hC hS
    have h' := (h.comp O₁.toFun).mono (fun _ hw ↦ mem_image_of_mem _ hw)
    have H := (outputFrame_invFun_isometry c).uniformContinuous.comp_tendstoUniformlyOn h'
    have hOut : O₂.invFun 1 = c.puncture 0 := by
      change (outputFrame c).invFun 1 = _
      rw [← outputFrame_output c, (outputFrame c).inverse.1
        (sphere_subset_closedBall (c.puncture_mem_discBoundary _))]
    change TendstoUniformlyOn (fun k z ↦ O₂.invFun ((A k).invFun (O₁.toFun z)))
      (fun _ ↦ O₂.invFun 1) atTop K at H
    rw [hOut] at H
    exact H.congr (Eventually.of_forall fun k _ hz ↦ (hrelInv k (hKS hz).1).symm)

end JainFirst.NativeInterface.V2.DomainTree

