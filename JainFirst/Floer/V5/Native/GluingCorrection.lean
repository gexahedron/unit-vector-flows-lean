module

public import JainFirst.Floer.V5.Native.GluingEnds
public import JainFirst.Floer.V5.Native.GluingRealization
public import JainFirst.StripGluingCorrection
import all JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5_1.Native
import all JainFirst.StripGluingNewton

/-!
# Native nonlinear correction with interior K and transverse corners

The existing Neumann and Newton theorems apply to the actual V5.1 nonlinear charts,
even when their Banach spaces depend on the neck length. The output consists of native
configurations for the same K, J, flow data and generators. The quadratic estimate and
the passage from an observed residual zero to native equations are proved.

The geometric chart construction, smoothness and finite energy of completed zeros,
uniform derivative and residual estimates, and the approximate inverse estimate remain
explicit hypotheses. Pointwise section identities are required only on completed zeros
and actual native configurations, rather than on nonsmooth Sobolev maps. Uniqueness is
in a small right-inverse slice. Recovery of all nearby Gromov limits, gauge separation,
and class sums are additional work; this conditional theorem does not close `native_gluing`.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V5.NativeGluing

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : V5_1.InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

/-- Native Fredholm realization and low-index regularity split the broken operator.
The right inverses act on the very same native completions and fixed end weights. -/
theorem exists_broken_native_rightInverse
    (W : V5_1.EndWeightData D) (A : V5_1.NativeAnalyticData D K φ F)
    (hreal : V5_1.AnalyticRealization D K φ F W A)
    (hreg : V5_1.Regularity D K φ F A)
    {m n : ℕ} {X : Fin (m + 1 + 1) → Option V2.Label}
    {Y : Fin (n + 1 + 1) → Option V2.Label}
    {x : ∀ i : Fin (m + 1), D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last (m + 1)))}
    {y : ∀ i : Fin (n + 1), D.Generators (Y i.castSucc) (Y i.succ)}
    {w : D.Generators (Y 0) (Y (Fin.last (n + 1)))}
    (u : V5_1.NativeConfiguration D K φ F (m + 1) X x z)
    (v : V5_1.NativeConfiguration D K φ F (n + 1) Y y w)
    (hu : V5_1.quotientIndex D K φ F A u = 0 ∨ V5_1.quotientIndex D K φ F A u = 1)
    (hv : V5_1.quotientIndex D K φ F A v = 0 ∨ V5_1.quotientIndex D K φ F A v = 1) :
    let Au := A (m + 1) X x z u
    let Av := A (n + 1) Y y w v
    ∃ (Qu : Au.target →L[ℝ] Au.source) (Qv : Av.target →L[ℝ] Av.source),
      Au.linearization.comp Qu = ContinuousLinearMap.id ℝ Au.target ∧
      Av.linearization.comp Qv = ContinuousLinearMap.id ℝ Av.target ∧
      (Au.linearization.prodMap Av.linearization).comp (Qu.prodMap Qv) =
        ContinuousLinearMap.id ℝ (Au.target × Av.target) := by
  exact StripGluing.exists_broken_rightInverse _ _ (hreal.2 m X x z u).2.2
    (hreal.2 n Y y w v).2.2 ((hreg m X x z u).2 hu) ((hreg n Y y w v).2 hv)

/-- Uniform correction produces actual native trees and uniqueness among all native
configurations represented in the displayed small slice. Every geometric estimate is an
explicit premise; no native-solution existence or quadratic-estimate field is assumed. -/
theorem eventually_exists_unique_native_of_estimates {n : ℕ}
    (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    (A : ℝ → V5_1.NativeOperatorChart (V := V) (E := E) n X)
    (T : ∀ R, (A R).source → TreedMap (V := V) (E := E) X)
    (S : ∀ R, (A R).target →L[ℝ] (A R).source)
    {a B C δ r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 < r) (hδ : 0 < δ)
    (hsmall : 8 * B * C * r ≤ 1)
    (hraw : ∀ R b, (A R).raw b = rawTree n X (T R b))
    (hobserve : ∀ R, Injective (A R).observe)
    (hadmissible : ∀ᶠ R in atTop, ∀ b ∈ closedBall (0 : (A R).source) r,
      (A R).nonlinear b = 0 → V5_1.TreedAdmissible D K φ X x z (T R b))
    (hextension : ∀ᶠ R in atTop, ∀ b ∈ closedBall (0 : (A R).source) r,
      (A R).nonlinear b = 0 → FlowExtensionEquation F (T R b))
    (hsection : ∀ᶠ R in atTop, ∀ b ∈ closedBall (0 : (A R).source) r,
      ((A R).nonlinear b = 0 ∨ ∃ v : V5_1.NativeConfiguration D K φ F n X x z,
        V5_1.rawConfiguration D K φ F n X x z v = (A R).raw b) → ∀ p,
        (A R).observe ((A R).nonlinear b) p = (A R).frame b p
          (V5_1.nativeResidual D K φ F n X ((A R).raw b) p))
    (hderivative : ∀ᶠ R in atTop, ∀ b ∈ closedBall (0 : (A R).source) r,
      DifferentiableAt ℝ (A R).nonlinear b ∧
        ‖fderiv ℝ (A R).nonlinear b - (A R).linearization‖ ≤ C * ‖b‖)
    (hS : ∀ᶠ R in atTop, ‖S R‖ ≤ B)
    (happrox : Tendsto
      (fun R ↦ ‖(A R).linearization.comp (S R) -
        ContinuousLinearMap.id ℝ (A R).target‖) atTop (𝓝 0))
    (hdefect : ∀ᶠ R in atTop, ‖(A R).nonlinear 0‖ ≤ a * Real.exp (-(δ * R))) :
    ∀ᶠ R in atTop, ∃ (Q : (A R).target →L[ℝ] (A R).source) (b : (A R).source)
      (u : V5_1.NativeConfiguration D K φ F n X x z),
      (A R).linearization.comp Q = ContinuousLinearMap.id ℝ (A R).target ∧
      ‖Q‖ ≤ 2 * B ∧ b ∈ closedBall (0 : (A R).source) r ∧ b ∈ Q.range ∧
      (A R).nonlinear b = 0 ∧
      V5_1.rawConfiguration D K φ F n X x z u = (A R).raw b ∧
      ‖b‖ ≤ 4 * B * a * Real.exp (-(δ * R)) ∧
      (∀ c ∈ closedBall (0 : (A R).source) r, c ∈ Q.range →
        ∀ v : V5_1.NativeConfiguration D K φ F n X x z,
          V5_1.rawConfiguration D K φ F n X x z v = (A R).raw c → c = b ∧ v = u) ∧
      Tendsto (fun k : ℕ ↦
        (StripGluing.picardMap (A R).nonlinear (A R).linearization Q)^[k] 0)
        atTop (𝓝 b) := by
  have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-(δ * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
  have hsize : ∀ᶠ R in atTop, (2 * B) * (a * Real.exp (-(δ * R))) ≤ r / 2 := by
    have ht : Tendsto (fun R : ℝ ↦ (2 * B) * (a * Real.exp (-(δ * R))))
        atTop (𝓝 0) := by simpa using (hexp.const_mul a).const_mul (2 * B)
    exact (ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < r / 2))).mono
      fun _ h ↦ h.le
  have herr : ∀ᶠ R in atTop, ‖(A R).linearization.comp (S R) -
      ContinuousLinearMap.id ℝ (A R).target‖ ≤ 1 / 2 :=
    (happrox.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ h ↦ h.le
  filter_upwards [hadmissible, hextension, hsection, hderivative, hS, herr,
    hdefect, hsize] with R ha he hs hd hSR herror hdef hsz
  obtain ⟨Q, hQ, hQN⟩ := StripGluing.exists_rightInverse_of_approx_half
    (A R).linearization (S R) herror
  have hQN' : ‖Q‖ ≤ 2 * B := hQN.trans (by gcongr)
  have hquadratic (c d : (A R).source) (hc : c ∈ closedBall (0 : (A R).source) r)
      (hd' : d ∈ closedBall (0 : (A R).source) r) :
      ‖StripGluing.remainder (A R).nonlinear (A R).linearization c -
          StripGluing.remainder (A R).nonlinear (A R).linearization d‖ ≤
        C * (‖c‖ + ‖d‖) * ‖c - d‖ :=
    StripGluing.quadratic_estimate_of_derivative_bound hC
      (fun b hb ↦ (hd b hb).1) (fun b hb ↦ (hd b hb).2) hc hd'
  have hsm : 4 * (2 * B) * C * r ≤ 1 := by nlinarith
  have hdf : (2 * B) * ‖(A R).nonlinear 0‖ ≤ r / 2 :=
    (mul_le_mul_of_nonneg_left hdef (by positivity)).trans hsz
  obtain ⟨b, hb, hbQ, hbzero, hbnorm, hunique, hiter⟩ :=
    StripGluing.exists_unique_zero_in_slice (A R).nonlinear (A R).linearization Q
      (by positivity) hC hr.le hQ hQN' (fun c hc d hd ↦ hquadratic c d hc hd) hsm hdf
  obtain ⟨u, hu⟩ := exists_native_of_chart_zero D K φ F (A R) b (T R b) (hraw R b)
    (ha b hb hbzero) (hs b hb (Or.inl hbzero)) (he b hb hbzero) hbzero
  refine ⟨Q, b, u, hQ, hQN', hb, hbQ, hbzero, hu, ?_, ?_, hiter⟩
  · calc
      ‖b‖ ≤ 2 * (2 * B) * ‖(A R).nonlinear 0‖ := hbnorm
      _ ≤ 2 * (2 * B) * (a * Real.exp (-(δ * R))) :=
        mul_le_mul_of_nonneg_left hdef (by positivity)
      _ = _ := by ring
  · intro c hc hcQ v hv
    have hczero : (A R).nonlinear c = 0 := by
      apply hobserve R
      funext p
      have hres : V5_1.nativeResidual D K φ F n X ((A R).raw c) p = 0 := by
        rw [← hv]
        exact congrFun (nativeResidual_zero D K φ F n X x z v) p
      simpa only [hres, map_zero, Pi.zero_apply] using hs c hc (Or.inr ⟨v, hv⟩) p
    have hcb := hunique c hc hcQ hczero
    refine ⟨hcb, ?_⟩
    apply rawConfiguration_injective D K φ F n X x z
    exact hv.trans ((congrArg (A R).raw hcb).trans hu.symm)

end JainFirst.Floer.V5.NativeGluing
