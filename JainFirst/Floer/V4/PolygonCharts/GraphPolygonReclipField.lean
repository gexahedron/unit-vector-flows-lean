module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube
import all JainFirst.Floer.V4.PairExistence.SpherePairRotation
import all JainFirst.TiltedTorusRotations

/-! A reference field whose dependence along deep collars factors through
the capped transverse curve and the actual moving polygon point. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open JainFirst.NativeInterface.V2.MarkedAffineSplice
  JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {E : Type} [Fintype E] {n : ℕ} {d : PolygonDomain n} {hn : 1 ≤ n}

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "Rot" => (D → M₃)
local notation "Features" => ((Fin (n + 1) → ℝ) × Rot)
local notation "Inputs" => (Features × (Raw × Raw))

/-- Actual point in raw Cartesian coordinates. -/
def polygonRawSpherePoint (x : P) : Raw :=
  fun j ↦ ofLp (x j : Vec3)

theorem contMDiff_polygonRawSpherePoint :
    ContMDiff Iₛ 𝓘(ℝ, Raw) ∞ (polygonRawSpherePoint (E := E)) :=
  contMDiff_pi_module_iff.2 fun j ↦ contMDiff_unitSphere_raw.comp (contMDiff_apply (i := j))

/-- Reclip a smooth frame using the actual pair rotation from the capped
point to the original polygon value. -/
def graphPolygonReclipFeatures (a : Inputs) : Features :=
  (a.1.1, fun j ↦ spherePairRotationMatrix (a.2.1 j) (a.2.2 j) * a.1.2 j)

def graphPolygonReclipFeatureDomain : Set Inputs :=
  {a | ∀ j, let x := a.2.1 j + a.2.2 j; x ⬝ᵥ x ≠ 0}

theorem isOpen_graphPolygonReclipFeatureDomain :
    IsOpen (graphPolygonReclipFeatureDomain (n := n) (E := E)) := by
  rw [show graphPolygonReclipFeatureDomain (n := n) (E := E) =
      ⋂ j : D, {a : Inputs | let x := a.2.1 j + a.2.2 j; x ⬝ᵥ x ≠ 0} by ext; simp [graphPolygonReclipFeatureDomain]]
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_ne_fun ?_ continuous_const
  simp only [vec3_dotProduct, Pi.add_apply]
  fun_prop

theorem contDiffOn_graphPolygonReclipFeatures :
    ContDiffOn ℝ ∞ (graphPolygonReclipFeatures (n := n) (E := E))
      (graphPolygonReclipFeatureDomain (n := n) (E := E)) := by
  refine (contDiff_fst.comp contDiff_fst).contDiffOn.prodMk (contDiffOn_pi.2 fun j ↦ ?_)
  have hs : ContDiff ℝ ∞ (fun a : Inputs ↦ (a.2.1 j, a.2.2 j)) := by fun_prop
  have hR : ContDiff ℝ ∞ (fun a : Inputs ↦ a.1.2 j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ M₃) j).contDiff.comp
      (contDiff_snd.comp contDiff_fst)
  have hmap : MapsTo (fun a : Inputs ↦ (a.2.1 j, a.2.2 j)) graphPolygonReclipFeatureDomain
      {p | (p.1 + p.2) ⬝ᵥ (p.1 + p.2) ≠ 0} := fun _ h ↦ h j
  exact (contDiffOn_spherePairRotationMatrix.comp hs.contDiffOn hmap).mul hR.contDiffOn

/-- The centre of every deep actual chart is evaluated at a fixed signed
length after clipping, with the same transverse coordinate. -/
theorem clippedSource_end_cap (R : AffineEndRadii d hn) {c : ℝ} (hc : 0 ≤ c)
    (i : Fin (n + 1)) (q : ℝ × ℝ)
    (hq : q ∈ endHalfStrip (decide (i = 0)))
    (hl : if i = 0 then q.1 ≤ -(c + 1) else c + 1 ≤ q.1) :
    R.clippedSource c ((R.chart i).toFun q) =
      (R.chart i).toFun (if i = 0 then -(c + 1) else c + 1, q.2) := by
  have hp := R.chartCoordinate_chart i hq.2
  have hd : endLengthExceeds (decide (i = 0)) c q.1 := by
    by_cases hi : i = 0
    · simp [hi] at hl
      simpa [endLengthExceeds, hi] using (show q.1 < -c by linarith)
    · simp [hi] at hl
      simpa [endLengthExceeds, hi] using (show c < q.1 by linarith)
  have h := R.clippedSource_eq_chart c hc i ((R.chart i).mapsTo_surface hq)
    (by rw [hp]; exact hd)
  rw [hp, collarLengthClip_eq_cap (by simpa using hl)] at h
  simpa using h

/-- A genuine choice of reference field with explicit dependence on the
capped source and the current sphere point. The certificate is kept. -/
theorem exists_graphPolygonReclipField (R : AffineEndRadii d hn)
    (u : ℂ → P) (hu : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ u d.surface)
    (ends : Fin (n + 1) → C(ChordInterval, P))
    (hEnd : ∀ i, TendstoUniformlyOn
      (fun s (t : ChordInterval) ↦ u ((R.chart i).toFun (s, t)))
      (ends i) (endFilter (decide (i = 0))) univ) :
    ∃ (c : ℝ) (A₀ A : GraphPolygonReferenceField d u),
      0 ≤ c ∧ (∀ w ∈ d.surface, dist (u (R.clippedSource c w)) (u w) < 1) ∧
      ∀ w ∈ d.surface, A.features w = graphPolygonReclipFeatures
        (A₀.features (R.clippedSource c w),
          polygonRawSpherePoint (u (R.clippedSource c w)), polygonRawSpherePoint (u w)) := by
  classical
  obtain ⟨A₀⟩ := exists_graphPolygonReferenceField R u hu ends hEnd
  obtain ⟨c, hc, hClose⟩ := R.exists_clippedSource_close u ends hEnd zero_lt_one
  let C := R.clippedSource c
  let a (w : ℂ) : Inputs :=
    (A₀.features (C w), polygonRawSpherePoint (u (C w)), polygonRawSpherePoint (u w))
  have hC : MapsTo C d.surface d.surface := R.clippedSource_mapsTo_surface hc
  have hCd : ContDiffOn ℝ ∞ C d.surface :=
    fun _ hw ↦ (R.clippedSource_contDiffAt c hw).contDiffWithinAt
  have hraw := (contMDiff_polygonRawSpherePoint.comp_contMDiffOn hu).contDiffOn
  have ha : ContDiffOn ℝ ∞ a d.surface :=
    (A₀.contDiffOn_features.comp hCd hC).prodMk ((hraw.comp hCd hC).prodMk hraw)
  have hdist {w : ℂ} (hw : w ∈ d.surface) (j : D) :
      (ofLp (u (C w) j : Vec3) + ofLp (u w j : Vec3)) ⬝ᵥ
      (ofLp (u (C w) j : Vec3) + ofLp (u w j : Vec3)) ≠ 0 :=
    rotationPairDenominator_ne_zero_of_dist_lt
      ((dist_le_pi_dist _ _ j).trans_lt (hClose w hw))
  have hMap : MapsTo a d.surface graphPolygonReclipFeatureDomain :=
    fun w hw j ↦ hdist hw j
  let Rw (w : ℂ) (j : D) : SO₃ :=
    if hw : w ∈ d.surface then
      spherePairRotation (u (C w) j) (u w j) (hdist hw j) * A₀.transport.rotation (C w) j
    else 1
  have hR {w : ℂ} (hw : w ∈ d.surface) :
      (fun j ↦ (Rw w j : M₃)) = (graphPolygonReclipFeatures (a w)).2 := by
    funext j
    simp only [Rw, dite_eq_left hw, Submonoid.coe_mul, spherePairRotation]
    rfl
  have hSmooth : ContDiffOn ℝ ∞ (fun w j ↦ (Rw w j : M₃)) d.surface :=
    ((contDiffOn_graphPolygonReclipFeatures.comp ha hMap).snd).congr fun w hw ↦ hR hw
  have hBase (w : ℂ) (hw : w ∈ d.surface) :
      TiltedTorus.productRotation (Rw w) (u 0) = u w := by
    funext j
    apply Subtype.ext
    apply ofLp_injective (p := 2)
    change ofLp (TiltedTorus.sphereRotation (Rw w j) (u 0 j) : Vec3) = ofLp (u w j : Vec3)
    rw [TiltedTorus.sphereRotation_coordinates, congrFun (hR hw) j]
    change (spherePairRotationMatrix (ofLp (u (C w) j : Vec3)) (ofLp (u w j : Vec3)) *
      (A₀.transport.rotation (C w) j : M₃)) *ᵥ ofLp (u 0 j : Vec3) = _
    rw [← mulVec_mulVec]
    have he := congrArg (fun p : P ↦ ofLp (p j : Vec3)) (A₀.transport.rotation_base_eq _ (hC hw))
    change ofLp (TiltedTorus.sphereRotation (A₀.transport.rotation (C w) j) (u 0 j) : Vec3) =
      ofLp (u (C w) j : Vec3) at he
    rw [TiltedTorus.sphereRotation_coordinates] at he
    rw [he]
    exact spherePairRotationMatrix_mulVec (unitSphere_dotProduct_self _) (unitSphere_dotProduct_self _)
      (hdist hw j)
  let A : GraphPolygonReferenceField d u :=
    ⟨⟨Rw, hSmooth, hBase⟩, A₀.weights ∘ C, A₀.smooth.comp hCd hC,
      fun w j ↦ A₀.bounded (C w) j,
      fun i w hw ↦ A₀.onSide i (C w) (R.clippedSource_mapsTo_side hc i hw)⟩
  refine ⟨c, A₀, A, hc, hClose, fun w hw ↦ ?_⟩
  exact Prod.ext rfl (hR hw)

end JainFirst.Floer.V4
