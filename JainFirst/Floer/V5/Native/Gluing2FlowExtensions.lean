module

public import JainFirst.Floer.V5.Native.GluingRealization
public import JainFirst.Floer.V5.FlowFiniteEdges
import all JainFirst.Floer.V5.Native.GluingRealization
import all JainFirst.Floer.V5.FlowFiniteEdges
import all JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5.TreedDisks
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all TauCeti.Geometry.Manifold.Flow.Basic

/-!
# Complete native trajectories from the physical residual

The physical residual tests only the actual finite and half-infinite flow intervals.
Smooth native flow fields on compact brane parameter manifolds have complete
two-time flows. ODE uniqueness on an interval and continuity at its endpoints give
global trajectory extensions agreeing on every physical interval.

Replacing the unobserved extensions therefore recovers a native configuration from
a residual zero without an extra off-interval ODE premise. The conclusion uses the
physical equality in V5.1's chart realization, rather than equality of unused
trajectory extensions. Smoothness, incidence, energy and stability of completed
zeros still have to be proved when constructing a Banach chart.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V5.NativeGluing

variable {V E : Type} [Fintype V] [Fintype E]
  {F : FlowData (V := V) (E := E)}

/-- The actual observations defining the existing native tree topology. Trajectory
extensions are absent; all angles, component maps, physical paths and lengths are retained. -/
def treeCoordinates {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) :
    Σ S : TreedShape n, (∀ a, Fin (S.arity a + 1) → ℝ) ×
      (Fin (S.extraVertices + 1) → C(closedDisc, Dart E → UnitSphere)) ×
      (S.Port → C(ChordInterval, Dart E → UnitSphere)) × (S.Port → ℝ) :=
  ⟨u.shape, ((fun a ↦ (u.domain a).angle), u.map, u.path, u.length)⟩

omit [Fintype V] [Fintype E] in
/-- These physical coordinate observations are continuous in the pre-existing topology. -/
theorem continuous_treeCoordinates {n : ℕ} {X : Fin (n + 1) → Option V2.Label} :
    Continuous (treeCoordinates (V := V) (E := E) (X := X)) :=
  continuous_induced_dom

omit [Fintype V] [Fintype E] in
/-- Continuity of the recorded observations suffices for continuity of a native raw family. -/
theorem continuous_of_treeCoordinates {P : Type*} [TopologicalSpace P] {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label} {u : P → TreedMap (V := V) (E := E) X}
    (h : Continuous (fun p ↦ treeCoordinates (u p))) : Continuous u :=
  continuous_induced_rng.2 h

private theorem extend_edge_trajectory (hF : SmoothFlows F) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port)
    (J I : Set ℝ) (c : ℝ)
    (hcover : ∀ t ∈ J, ∃ a b, c ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Ioo a b ⊆ J)
    (hclosure : I ⊆ closure J)
    (γ : ℝ → braneSpace V E (V2.decoration (S.left X p)))
    (hγ : ContMDiff 𝓘(ℝ) (braneModel V E (V2.decoration (S.left X p))) ∞ γ)
    (hODE : ∀ t ∈ J, mfderiv 𝓘(ℝ)
      (braneModel V E (V2.decoration (S.left X p))) γ t 1 =
        F.vector n X S p t (γ t)) :
    ∃ η : ℝ → braneSpace V E (V2.decoration (S.left X p)),
      ContMDiff 𝓘(ℝ) (braneModel V E (V2.decoration (S.left X p))) ∞ η ∧
      (∀ t, mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (S.left X p))) η t 1 =
        F.vector n X S p t (η t)) ∧ EqOn η γ I := by
  let η := fun t ↦ edgeFlow F n X S p c t (γ c)
  have hη : ContMDiff 𝓘(ℝ)
      (braneModel V E (V2.decoration (S.left X p))) ∞ η :=
    (hF.contMDiff_edgeFlow n X S p).comp
      ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)
  have hηODE t : mfderiv 𝓘(ℝ)
      (braneModel V E (V2.decoration (S.left X p))) η t 1 =
        F.vector n X S p t (η t) := by
    have hd := hasMFDerivAt_timeDependentFlowOf ((hF.2 n X S p).of_le (by simp))
      (s := c) (t := t) (x := γ c) (hF.complete_edgeSuspension n X S p |>.mem_flowDomain _ _)
    have he := congrArg (fun L ↦ L (1 : ℝ)) hd.mfderiv
    change _ = (1 : ℝ) • F.vector n X S p t
      (timeDependentFlowOf (F.vector n X S p) c t (γ c)) at he
    simpa only [η, edgeFlow, one_smul] using he
  have hderiv t (ht : t ∈ J) : HasMFDerivAt 𝓘(ℝ)
      (braneModel V E (V2.decoration (S.left X p))) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (F.vector n X S p t (γ t))) := by
    have hd := (hγ.mdifferentiable (by simp) t).hasMFDerivAt
    have heq : mfderiv 𝓘(ℝ)
        (braneModel V E (V2.decoration (S.left X p))) γ t =
          (1 : ℝ →L[ℝ] ℝ).smulRight (F.vector n X S p t (γ t)) := by
      apply ContinuousLinearMap.ext
      intro r
      change ℝ at r
      change mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (S.left X p))) γ t r =
        r • F.vector n X S p t (γ t)
      rw [← hODE t ht, ← map_smul]
      simp
    rwa [heq] at hd
  have heq : EqOn η γ J := by
    intro t ht
    obtain ⟨a, b, hc, ht', hsub⟩ := hcover t ht
    exact timeDependentFlowOf_eq_of_hasMFDerivAt ((hF.2 n X S p).of_le (by simp))
      (fun s hs ↦ hderiv s (hsub hs)) hc ht'
  exact ⟨η, hη, hηODE, (heq.closure hη.continuous hγ.continuous).mono hclosure⟩

/-- Every used physical flow interval admits a smooth global solution extension of the
same prescribed time-dependent field, agreeing at every physical time including endpoints. -/
theorem exists_flowInterval_extension (hF : SmoothFlows F) {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label} (u : TreedMap (V := V) (E := E) X)
    (p : u.shape.Port) (hp : u.shape.Used p)
    (hl : p.2 = 0 → p.1 ≠ 0 → 0 < u.length p)
    (hγ : ContMDiff 𝓘(ℝ) (braneModel V E
      (V2.decoration (u.shape.left X p))) ∞ (u.trajectory p))
    (hODE : ∀ t ∈ V5_1.flowInterval u p, mfderiv 𝓘(ℝ)
      (braneModel V E (V2.decoration (u.shape.left X p))) (u.trajectory p) t 1 =
        F.vector n X u.shape p t (u.trajectory p t)) :
    ∃ η : ℝ → braneSpace V E (V2.decoration (u.shape.left X p)),
      ContMDiff 𝓘(ℝ) (braneModel V E (V2.decoration (u.shape.left X p))) ∞ η ∧
      (∀ t, mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (u.shape.left X p))) η t 1 =
        F.vector n X u.shape p t (η t)) ∧ EqOn η (u.trajectory p) (V5_1.flowInterval u p) := by
  have hused : ¬ ¬ u.shape.Used p := not_not.mpr hp
  by_cases hi : p.2 = 0
  · by_cases hv : p.1 = 0
    · have he : V5_1.flowInterval u p = Iic 0 := by
        simp only [V5_1.flowInterval, ite_eq_right hused, hi, hv, ↓reduceIte]
      apply extend_edge_trajectory hF n X u.shape p (Iio 0) (V5_1.flowInterval u p) (-1)
        (fun t ht ↦ ⟨min (-1) t - 1, 0, ⟨by linarith [min_le_left (-1) t], by norm_num⟩,
          ⟨by linarith [min_le_right (-1) t], ht⟩, fun _ hs ↦ hs.2⟩)
        (by rw [he, closure_Iio]) (u.trajectory p) hγ
      exact fun t ht ↦ hODE t (he ▸ ht.le)
    · have hlen := hl hi hv
      have he : V5_1.flowInterval u p = Icc 0 (u.length p) := by
        simp only [V5_1.flowInterval, ite_eq_right hused, hi, hv, ↓reduceIte]
      apply extend_edge_trajectory hF n X u.shape p (Ioo 0 (u.length p))
        (V5_1.flowInterval u p) (u.length p / 2)
        (fun t ht ↦ ⟨0, u.length p, ⟨by linarith, by linarith⟩, ht, subset_rfl⟩)
        (by rw [he, closure_Ioo hlen.ne]) (u.trajectory p) hγ
      exact fun t ht ↦ hODE t (he ▸ Ioo_subset_Icc_self ht)
  · have he : V5_1.flowInterval u p = Ici 0 := by
      simp only [V5_1.flowInterval, ite_eq_right hused, hi, ↓reduceIte]
    apply extend_edge_trajectory hF n X u.shape p (Ioi 0) (V5_1.flowInterval u p) 1
      (fun t ht ↦ ⟨0, max 1 t + 1, ⟨by norm_num, by linarith [le_max_left 1 t]⟩,
        ⟨ht, by linarith [le_max_right 1 t]⟩, fun _ hs ↦ hs.1⟩)
      (by rw [he, closure_Ioi]) (u.trajectory p) hγ
    exact fun t ht ↦ hODE t (he ▸ ht.le)

variable {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : V5_1.InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- A residual-zero admissible tree has a physically identical native tree when the actual
flow fields are smooth. Its off-interval trajectories are constructed by complete evolution. -/
theorem exists_tree_of_residual_zero_smoothFlows (hF : SmoothFlows F) {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : TreedMap (V := V) (E := E) X)
    (ha : V5_1.TreedAdmissible D K φ X x z u)
    (hr : V5_1.treeResidual D K φ F u = 0) :
    ∃ v : V5_1.TreeConfiguration D K φ F X x z,
      V5_1.PhysicallyEqual (rawTree n X u) (rawTree n X v.val) ∧
        treeCoordinates v.val = treeCoordinates u := by
  classical
  rcases ha with ⟨hvalid, hside, hdisc, hpath, hlength, hunused, hflow,
    hattach, hroot, hleaf⟩
  dsimp only [TreedShape.Valid] at hvalid
  have hpositive (p : u.shape.Port) (hi : p.2 = 0) (hv : p.1 ≠ 0) :
      0 < u.length p := by
    obtain ⟨w, i, hpar, _⟩ := hvalid.2.2.2.2.2.1 p.1 hv
    have hp0 : p = ⟨p.1, 0⟩ := by
      exact Sigma.ext rfl (heq_of_eq hi)
    simpa only [hp0] using (hattach p.1 w i hpar).2.1
  have hODE (p : u.shape.Port) (hs : V2.decoration (u.shape.left X p) =
      V2.decoration (u.shape.right X p)) (t : ℝ) (ht : t ∈ V5_1.flowInterval u p) :
      mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (u.shape.left X p)))
        (u.trajectory p) t 1 = F.vector n X u.shape p t (u.trajectory p t) := by
    have h := congrFun hr (.flow p.1.val p.2.val t)
    have hz : mfderiv (braneModel V E (V2.decoration (u.shape.left X p)))
        (sphereProductModel (Dart E)) (placedParam G φ g _) (u.trajectory p t)
        (mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (u.shape.left X p)))
          (u.trajectory p) t 1 - F.vector n X u.shape p t (u.trajectory p t)) = 0 := by
      simpa only [V5_1.treeResidual, dite_eq_left p.1.isLt, dite_eq_left p.2.isLt,
        ite_eq_left (And.intro ht hs), Pi.zero_apply] using h
    exact sub_eq_zero.mp
      (placedParam_injective_derivative G φ g _ _ (hz.trans (map_zero _).symm))
  have hext p (hp : u.shape.Used p) (hs : V2.decoration (u.shape.left X p) =
      V2.decoration (u.shape.right X p)) :=
    exists_flowInterval_extension hF u p hp (hpositive p) (hflow p hp hs) (hODE p hs)
  let T : ∀ p : u.shape.Port, C(ℝ, braneSpace V E
      (V2.decoration (u.shape.left X p))) := fun p ↦
    if h : u.shape.Used p ∧ V2.decoration (u.shape.left X p) =
        V2.decoration (u.shape.right X p) then
      ⟨(hext p h.1 h.2).choose, (hext p h.1 h.2).choose_spec.1.continuous⟩ else u.trajectory p
  have hT p (hp : u.shape.Used p) (hs : V2.decoration (u.shape.left X p) =
      V2.decoration (u.shape.right X p)) :
      ContMDiff 𝓘(ℝ) (braneModel V E (V2.decoration (u.shape.left X p))) ∞ (T p) ∧
      (∀ t, mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (u.shape.left X p))) (T p) t 1 =
        F.vector n X u.shape p t (T p t)) ∧
      EqOn (T p) (u.trajectory p) (V5_1.flowInterval u p) := by
    have heq : T p = ⟨(hext p hp hs).choose,
        (hext p hp hs).choose_spec.1.continuous⟩ := by
      dsimp only [T]
      rw [dite_eq_left (And.intro hp hs)]
    rw [heq]
    exact (hext p hp hs).choose_spec
  let v : TreedMap (V := V) (E := E) X := { u with trajectory := T }
  have hsol : V5_1.IsTreedSolution D K φ F X x z v := by
    refine ⟨hvalid, hside, ?_, hpath, hlength, hunused,
      fun p hp hs ↦ ⟨(hT p hp hs).1, (hT p hp hs).2.1⟩, ?_, ?_, ?_⟩
    · intro a
      refine ⟨(hdisc a).1.mono subset_union_left, ?_, (hdisc a).2.1, (hdisc a).2.2⟩
      intro w hw
      have h := congrFun hr (.disc a.val w)
      simpa only [v, V5_1.treeResidual, dite_eq_left a.isLt, ite_eq_left hw,
        Pi.zero_apply, sub_eq_zero] using h
    · intro a b i hpar
      obtain ⟨hs, hl, hstart, hend, hparam⟩ := hattach a b i hpar
      have ha0 : a ≠ 0 := by
        intro ha0
        rw [ha0, hvalid.1] at hpar
        contradiction
      refine ⟨hs, hl, hstart, hend, ?_⟩
      intro t
      have ht : u.length ⟨a, 0⟩ * (t : ℝ) ∈ V5_1.flowInterval u ⟨a, 0⟩ := by
        simp only [V5_1.flowInterval, TreedShape.Used, true_or, not_true_eq_false,
          ↓reduceIte, ha0, mem_Icc]
        exact ⟨mul_nonneg hl.le t.property.1, mul_le_of_le_one_right hl.le t.property.2⟩
      change u.path ⟨a, 0⟩ t = placedParam G φ g _
        (T ⟨a, 0⟩ (u.length ⟨a, 0⟩ * (t : ℝ)))
      rw [(hT ⟨a, 0⟩ (Or.inl rfl) hs).2.2 ht]
      exact hparam t
    · dsimp only at hroot ⊢
      refine ⟨hroot.1, hroot.2.1, ?_⟩
      intro t ht
      refine ⟨fun hs ↦ ?_, (hroot.2.2 t ht).2⟩
      have hsp : V2.decoration (u.shape.left X ⟨0, 0⟩) =
          V2.decoration (u.shape.right X ⟨0, 0⟩) := by
        change V2.decoration (X (u.shape.position 0 0)) =
          V2.decoration (X (u.shape.position 0 (Fin.last _)))
        rwa [hvalid.2.2.1, hvalid.2.2.2.1]
      have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
      have htime : 1 - (t : ℝ)⁻¹ ∈ V5_1.flowInterval u ⟨0, 0⟩ := by
        simp only [V5_1.flowInterval, TreedShape.Used, true_or, not_true_eq_false,
          ↓reduceIte, mem_Iic]
        have hi : 1 ≤ (t : ℝ)⁻¹ := (one_le_inv₀ ht0).2 t.property.2
        linarith
      change u.path ⟨0, 0⟩ t = placedParam G φ g _ (T ⟨0, 0⟩ (1 - (t : ℝ)⁻¹))
      rw [(hT ⟨0, 0⟩ (Or.inl rfl) hsp).2.2 htime]
      exact ((hroot.2.2 t ht).1 hs)
    · intro k
      have h := hleaf k
      dsimp only at h ⊢
      refine ⟨h.1, h.2.1, ?_⟩
      intro t ht
      refine ⟨fun hs ↦ ?_, (h.2.2 t ht).2⟩
      let p : u.shape.Port := ⟨(u.shape.leaf k).1, (u.shape.leaf k).2.succ⟩
      have hp : u.shape.Used p := Or.inr ⟨k, (u.shape.leaf k).2, rfl, rfl⟩
      have hsp : V2.decoration (u.shape.left X p) =
          V2.decoration (u.shape.right X p) := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hpos⟩ := hvalid
        change V2.decoration (X (u.shape.position (u.shape.leaf k).1
          (u.shape.leaf k).2.castSucc)) =
          V2.decoration (X (u.shape.position (u.shape.leaf k).1 (u.shape.leaf k).2.succ))
        rwa [(hpos k).1, (hpos k).2]
      have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht
      have htime : (1 - (t : ℝ))⁻¹ - 1 ∈ V5_1.flowInterval u p := by
        simp only [V5_1.flowInterval, p, hp, not_true_eq_false, ↓reduceIte,
          Fin.succ_ne_zero, mem_Ici]
        have hi : 1 ≤ (1 - (t : ℝ))⁻¹ :=
          (one_le_inv₀ (by linarith : 0 < 1 - (t : ℝ))).2 (by linarith [t.property.1])
        linarith
      change u.path p t = placedParam G φ g _ (T p ((1 - (t : ℝ))⁻¹ - 1))
      rw [(hT p hp hsp).2.2 htime]
      exact (h.2.2 t ht).1 hs
  refine ⟨⟨v, hsol⟩, ?_, rfl⟩
  cases n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n => cases n <;> exact ⟨rfl, rfl, rfl⟩

/-- A completed zero yields a physically matching native configuration using smooth flows.
Admissibility and the exact observed section remain explicit chart-bootstrap obligations. -/
theorem exists_native_of_chart_zero_smoothFlows (hF : SmoothFlows F) {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (A : V5_1.NativeOperatorChart (V := V) (E := E) n X) (b : A.source)
    (u : TreedMap (V := V) (E := E) X) (hraw : A.raw b = rawTree n X u)
    (ha : V5_1.TreedAdmissible D K φ X x z u)
    (hsection : ∀ p, A.observe (A.nonlinear b) p =
      A.frame b p (V5_1.nativeResidual D K φ F n X (A.raw b) p))
    (hz : A.nonlinear b = 0) :
    ∃ v : V5_1.NativeConfiguration D K φ F n X x z,
      V5_1.PhysicallyEqual (A.raw b) (V5_1.rawConfiguration D K φ F n X x z v) := by
  have hr : V5_1.treeResidual D K φ F u = 0 := by
    funext p
    change V5_1.treeResidual D K φ F u p = 0
    apply (A.frame b p).injective
    rw [← nativeResidual_rawTree D K φ F n X u, ← hraw, map_zero,
      ← hsection p, hz, map_zero]
    rfl
  obtain ⟨v, hv⟩ := exists_tree_of_residual_zero_smoothFlows D K φ hF u ha hr
  refine ⟨nativeTree D K φ F n X x z v, ?_⟩
  rw [hraw, rawConfiguration_nativeTree]
  exact hv.1

end JainFirst.Floer.V5.NativeGluing
