module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReclipTailJet
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! The actual finite graph polygon background in the original source
norm, with exact bounded continuous cylindrical feature readout. -/

public noncomputable section

open Filter Function Matrix Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open JainFirst.NativeInterface
  JainFirst.NativeInterface.V2.MarkedAffineSplice Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

variable {E : Type} [Fintype E] {n : ℕ} {d : PolygonDomain n} {hn : 1 ≤ n}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Rot" => (D → M₃)
local notation "Features" => ((Fin (n + 1) → ℝ) × Rot)
local notation "Point" => (ℝ × ℝ)

/-- A native polygon with actual bounded end first jets has the required
smooth rotating field and the exact completed-section background. -/
theorem exists_graphPolygonJetBackground {form : SmoothTwoForm Iₛ P}
    (Q : Perturbation (form := form) d) {S : SobolevData} (hS : S.Valid d)
    {δ : ℝ} (hC : CylindricalOnEnds Q S δ)
    (R : AffineEndRadii d hn)
    (hCharts : ∀ i : Fin (n + 1), EqOn (Q.endChart i).toFun (R.chart i).toFun
      (endHalfStrip (decide (i = 0))))
    {labels : Fin (n + 1) → Set P} {ends : Fin (n + 1) → C(ChordInterval, P)}
    (u : Polygon Q labels ends) {rateCutoff : ℝ} (hRate : 0 ≤ rateCutoff)
    (hActual : ∀ i : Fin (n + 1), ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Point,
      q ∈ interior (endHalfStrip (decide (i = 0))) →
      (if i = 0 then q.1 < -rateCutoff else rateCutoff < q.1) →
      ‖fderiv ℝ (polygonRawSpherePoint ∘ u.toFun ∘ (Q.endChart i).toFun) q‖ ≤ C) :
    ∃ (A : GraphPolygonReferenceField d u.toFun)
      (background : d.surface →ᵇ (Features × (Features × Features))),
      ∀ w : d.surface, background w = polygonFeatureFirstJet d S A.features w.val := by
  have hEnds (i : Fin (n + 1)) : TendstoUniformlyOn
      (fun s (t : ChordInterval) ↦ u.toFun ((R.chart i).toFun (s, t)))
      (ends i) (endFilter (decide (i = 0))) univ := by
    apply (u.asymptotic i).congr
    filter_upwards [eventually_mem_endHalfStrip (decide (i = 0))] with s hs t _
    exact congrArg u.toFun (hCharts i (hs t t.property))
  obtain ⟨c, A₀, A, hc, hClose, hCert⟩ :=
    exists_graphPolygonReclipField R u.toFun u.smooth ends hEnds
  let r := max (c + 1) rateCutoff
  have hr : 0 ≤ r := hRate.trans (le_max_right _ _)
  refine ⟨A, ?_⟩
  apply exists_polygonFeatureFirstJet_bounded Q hS hC
    (A.contDiffOn_features.of_le (by simp)) hr
  intro i
  have hNear {q : Point} (hq : q ∈ interior (endHalfStrip (decide (i = 0)))) :
      (Q.endChart i).toFun =ᶠ[𝓝 q] (R.chart i).toFun := by
    filter_upwards [isOpen_interior.mem_nhds hq] with z hz using hCharts i (interior_subset hz)
  have hMoving : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Point,
      q ∈ interior (endHalfStrip (decide (i = 0))) →
      (if i = 0 then q.1 < -r else r < q.1) →
      ‖fderiv ℝ (polygonRawSpherePoint ∘ u.toFun ∘ (R.chart i).toFun) q‖ ≤ C := by
    obtain ⟨C, hC₀, hBound⟩ := hActual i
    refine ⟨C, hC₀, fun q hq hl ↦ ?_⟩
    have h : if i = 0 then q.1 < -rateCutoff else rateCutoff < q.1 := by
      by_cases hi : i = 0 <;> simp [hi] at hl ⊢ <;> linarith [le_max_right (c + 1) rateCutoff]
    have he : (polygonRawSpherePoint ∘ u.toFun ∘ (Q.endChart i).toFun) =ᶠ[𝓝 q]
        (polygonRawSpherePoint ∘ u.toFun ∘ (R.chart i).toFun) :=
      (hNear hq).fun_comp (polygonRawSpherePoint ∘ u.toFun)
    rw [← he.fderiv_eq]
    exact hBound q hq h
  obtain ⟨C, hBound⟩ := exists_reclip_endFeatureJet_bound R A₀ A hc hClose hCert
    u.smooth (le_max_left _ _) i hMoving
  refine ⟨C, fun q hq hl ↦ ?_⟩
  have he := (hNear hq).fun_comp A.features
  rw [he.self_of_nhds, he.fderiv_eq]
  exact hBound q hq hl

end JainFirst.Floer.V4
