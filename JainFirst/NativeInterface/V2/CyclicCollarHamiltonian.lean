module

public import JainFirst.NativeInterface.V2.CyclicCollarNeck
public import JainFirst.Floer.UnaryStripPerturbations
public import JainFirst.Floer.PolygonDataTransport
import all JainFirst.NativeInterface.V2.CyclicCollarNeck
import all JainFirst.NativeInterface.V2.CyclicCollarEnds
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.TriangleGaugeFormula
import all JainFirst.StableExtraction3Automorphisms
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics

/-!
The two actual cyclic frames give the same transverse coordinate under
reciprocal sewing. The exact pullback includes the source boundary and
allows a tangent vector in the positive sewing parameter.
-/

open Complex Function Metric Set TauCeti
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

private def neckReverse : DiscAutomorphism := StableExtraction.rotationDisc (-1) (by simp)

private theorem neckReverse_apply (z : ℂ) : neckReverse.toFun z = -z := neg_one_mul _

/-- The frame for the time coordinate, using the standard positive end at inputs. -/
def cyclicCollarTimeFrame {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) : DiscAutomorphism :=
  if i = 0 then cyclicCollarGauge d i else (cyclicCollarGauge d i).trans neckReverse

/-- The two-puncture coordinate region of a cyclic end. -/
def cyclicCollarNeckSurface {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) : Set ℂ :=
  {z | z ∈ closedDisc ∧ (cyclicCollarTimeFrame d i).toFun z ∈ canonicalDomain.surface}

private theorem cyclicCollarNeckSurface_eq {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) :
    cyclicCollarNeckSurface d i = closedDisc ∩
      (range (fun j : Fin 2 ↦ (cyclicCollarTimeFrame d i).invFun (canonicalDomain.puncture j)))ᶜ := by
  let A := cyclicCollarTimeFrame d i
  ext z
  constructor
  · rintro ⟨hz, ha⟩
    refine ⟨hz, ?_⟩
    rintro ⟨j, hj⟩
    exact ha.2 ⟨j, by
      rw [← hj, A.inverse.2 (sphere_subset_closedBall (canonicalDomain.puncture_mem_discBoundary j))]⟩
  · rintro ⟨hz, hz'⟩
    refine ⟨hz, A.mapsTo_closed hz, ?_⟩
    rintro ⟨j, hj⟩
    exact hz' ⟨j, (congrArg A.invFun hj).trans (A.inverse.1 hz)⟩

theorem cyclicCollarNeckSurface_uniqueDiffOn {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) :
    UniqueDiffOn ℝ (cyclicCollarNeckSurface d i) := by
  rw [cyclicCollarNeckSurface_eq]
  exact (DiscAutomorphism.uniqueDiffOn_closedDisc).inter (Set.finite_range _).isClosed.isOpen_compl

/-- Actual transverse coordinate in the two-marked collar frame. -/
def cyclicCollarNeckTime {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) : ℂ → ℝ :=
  unaryTime canonicalDomain ∘ (cyclicCollarTimeFrame d i).toFun

theorem cyclicCollarNeckTime_contDiffWithinAt {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3))
    {z : ℂ} (hz : z ∈ cyclicCollarNeckSurface d i) :
    ContDiffWithinAt ℝ ∞ (cyclicCollarNeckTime d i) closedDisc z :=
  (unaryTime_contDiffAt canonicalDomain hz.2).comp_contDiffWithinAt z
    ((cyclicCollarTimeFrame d i).contDiffOn_closedDisc z hz.1)

/-- The shared pair Hamiltonian one-form in the chosen collar. -/
def cyclicCollarNeckForm {M : Type} {n : ℕ} (H : ℝ × M → ℝ)
    (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) (z v : ℂ) (x : M) : ℝ :=
  fderivWithin ℝ (cyclicCollarNeckTime d i) closedDisc z v * H (cyclicCollarNeckTime d i z, x)

private def standardNeckGauge (s : ℝ) (hs : 0 < s) : DiscAutomorphism :=
  neckReverse.trans ((inverseDilation s hs).gauge.trans neckReverse)

private theorem standardNeckGauge_marks (s : ℝ) (hs : 0 < s) (j : Fin 2) :
    (standardNeckGauge s hs).toFun (canonicalDomain.puncture j) = canonicalDomain.puncture j := by
  let F := inverseDilation s hs
  have h₁ : F.gauge.toFun 1 = 1 := F.gauge_one
  have h₀ : F.gauge.toFun (-1) = -1 := by
    have h := F.gauge_real 0
    have hF : F.apply 0 = 0 := by simp [F, inverseDilation, BoundaryAffine.apply]
    have hC : realBoundaryPoint 0 = -1 := by simp [realBoundaryPoint, Complex.I_ne_zero]
    rwa [hF, hC] at h
  fin_cases j
  · change neckReverse.toFun (F.gauge.toFun (neckReverse.toFun (canonicalDomain.puncture 0))) =
      canonicalDomain.puncture 0
    simp only [puncture_zero, neckReverse_apply, h₀, neg_neg]
  · change neckReverse.toFun (F.gauge.toFun (neckReverse.toFun (canonicalDomain.puncture 1))) =
      canonicalDomain.puncture 1
    simp only [puncture_one, neckReverse_apply, neg_neg, h₁]

private theorem cyclicCollarSewingGauge_timeFrames {n m : ℕ} (root : PolygonDomain (n + 2))
    (i : Fin (n + 3)) (hi : i ≠ 0) (child : PolygonDomain (m + 2)) (s : ℝ) (hs : 0 < s)
    {z : ℂ} (hz : z ∈ closedDisc) :
    (cyclicCollarTimeFrame root i).toFun ((cyclicCollarSewingGauge root i child s hs).toFun z) =
      (standardNeckGauge s hs).toFun ((cyclicCollarTimeFrame child 0).toFun z) := by
  let G := cyclicCollarGauge root i
  let H := cyclicCollarGauge child 0
  let F := inverseDilation s hs
  let w := F.gauge.toFun (neckReverse.toFun (H.toFun z))
  have hw : w ∈ closedDisc := F.gauge.mapsTo_closed (neckReverse.mapsTo_closed (H.mapsTo_closed hz))
  rw [cyclicCollarTimeFrame, ite_eq_right hi, cyclicCollarTimeFrame,
    ite_eq_left (show (0 : Fin (m + 3)) = 0 from rfl)]
  change neckReverse.toFun (G.toFun (G.invFun w)) = neckReverse.toFun w
  rw [G.inverse.2 hw]

/-- The actual relative map sends the two-puncture output region into the input region. -/
theorem cyclicCollarSewingGauge_mapsTo_neckSurface {n m : ℕ} (root : PolygonDomain (n + 2))
    (i : Fin (n + 3)) (hi : i ≠ 0) (child : PolygonDomain (m + 2)) (s : ℝ) (hs : 0 < s) :
    MapsTo (cyclicCollarSewingGauge root i child s hs).toFun
      (cyclicCollarNeckSurface child 0) (cyclicCollarNeckSurface root i) := by
  intro z hz
  refine ⟨(cyclicCollarSewingGauge root i child s hs).mapsTo_closed hz.1, ?_⟩
  rw [cyclicCollarSewingGauge_timeFrames root i hi child s hs hz.1]
  exact canonicalDomain.mapsTo_surface_of_punctures (standardNeckGauge s hs) (standardNeckGauge_marks s hs) hz.2

/-- The sewing keeps time exactly, including along both sides of the neck. -/
theorem cyclicCollarSewingGauge_neckTime {n m : ℕ} (root : PolygonDomain (n + 2))
    (i : Fin (n + 3)) (hi : i ≠ 0) (child : PolygonDomain (m + 2)) (s : ℝ) (hs : 0 < s)
    {z : ℂ} (hz : z ∈ cyclicCollarNeckSurface child 0) :
    cyclicCollarNeckTime root i ((cyclicCollarSewingGauge root i child s hs).toFun z) =
      cyclicCollarNeckTime child 0 z := by
  simp only [cyclicCollarNeckTime, comp_apply, cyclicCollarSewingGauge_timeFrames root i hi child s hs hz.1]
  exact unaryTime_automorphism canonicalDomain canonicalDomain (standardNeckGauge s hs)
    (standardNeckGauge_marks s hs) hz.2

private theorem cyclicCollarNeckForm_pullback_of_eq {A M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {n m : ℕ} (H : ℝ × M → ℝ) (root : PolygonDomain (n + 2)) (i : Fin (n + 3))
    (child : PolygonDomain (m + 2)) (j : Fin (m + 3)) {U : Set A} {a : A}
    {f g : A → ℂ} {df dg : A →L[ℝ] ℂ} (ha : a ∈ U) (hU : UniqueDiffWithinAt ℝ U a)
    (hf : HasFDerivWithinAt f df U a) (hg : HasFDerivWithinAt g dg U a)
    (hfR : MapsTo f U (cyclicCollarNeckSurface root i)) (hgC : MapsTo g U (cyclicCollarNeckSurface child j))
    (ht : EqOn (cyclicCollarNeckTime root i ∘ f) (cyclicCollarNeckTime child j ∘ g) U)
    (v : A) (x : M) :
    cyclicCollarNeckForm H root i (f a) (df v) x = cyclicCollarNeckForm H child j (g a) (dg v) x := by
  have hDroot := ((cyclicCollarNeckTime_contDiffWithinAt root i (hfR ha)).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have hDchild := ((cyclicCollarNeckTime_contDiffWithinAt child j (hgC ha)).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have hF := hDroot.comp a hf (fun _ hu ↦ (hfR hu).1)
  have hG := hDchild.comp a hg (fun _ hu ↦ (hgC hu).1)
  have hD := ((hF.congr' ht.symm ha).fderivWithin hU).symm.trans (hG.fderivWithin hU)
  have hDv := congrArg (fun D : A →L[ℝ] ℝ ↦ D v) hD
  simp only [ContinuousLinearMap.comp_apply] at hDv
  have hT : cyclicCollarNeckTime root i (f a) = cyclicCollarNeckTime child j (g a) := ht ha
  simp only [cyclicCollarNeckForm, hDv, hT]

/-- Pullback of every shared pair Hamiltonian across the fixed reciprocal neck. -/
theorem cyclicCollarSewingGauge_neckForm {M : Type} {n m : ℕ} (H : ℝ × M → ℝ)
    (root : PolygonDomain (n + 2)) (i : Fin (n + 3)) (hi : i ≠ 0)
    (child : PolygonDomain (m + 2)) (s : ℝ) (hs : 0 < s) {z : ℂ}
    (hz : z ∈ cyclicCollarNeckSurface child 0) (v : ℂ) (x : M) :
    cyclicCollarNeckForm H root i ((cyclicCollarSewingGauge root i child s hs).toFun z)
      (fderivWithin ℝ (cyclicCollarSewingGauge root i child s hs).toFun closedDisc z v) x =
      cyclicCollarNeckForm H child 0 z v x := by
  let f := cyclicCollarSewingGauge root i child s hs
  have hf := (f.differentiableWithinAt_closedDisc hz.1).hasFDerivWithinAt.mono
    (show cyclicCollarNeckSurface child 0 ⊆ closedDisc from fun _ h ↦ h.1)
  exact cyclicCollarNeckForm_pullback_of_eq H root i child 0 hz
    (cyclicCollarNeckSurface_uniqueDiffOn child 0 z hz) hf
    (hasFDerivWithinAt_id (𝕜 := ℝ) z (cyclicCollarNeckSurface child 0))
    (cyclicCollarSewingGauge_mapsTo_neckSurface root i hi child s hs) (fun _ h ↦ h)
    (fun _ h ↦ cyclicCollarSewingGauge_neckTime root i hi child s hs h) v x

private def reciprocalDilationFormula (p : ℝ × ℂ) : ℂ :=
  affineNumerator p.1⁻¹ 0 p.2 / affineDenominator p.1⁻¹ 0 p.2

private theorem reciprocalDilationFormula_eq (p : ℝ × ℂ) (hs : 0 < p.1) (hz : p.2 ∈ closedDisc) :
    reciprocalDilationFormula p = (inverseDilation p.1 hs).gauge.toFun p.2 :=
  (scaleTranslate_formula p.1⁻¹ 0 (inv_pos.mpr hs) hz).symm

private theorem reciprocalDilationFormula_contDiffOn :
    ContDiffOn ℝ ∞ reciprocalDilationFormula (Ioi (0 : ℝ) ×ˢ closedDisc) := by
  intro p hp
  have hs : 0 < p.1 := hp.1
  have hA : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ ↦ ((q.1⁻¹ : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_fst.inv hs.ne')
  have hZ : ContDiffAt ℝ ∞ (Prod.snd : ℝ × ℂ → ℂ) p := contDiffAt_snd
  have hcommon := (hA.mul (contDiffAt_const (c := I))).mul ((contDiffAt_const (c := 1)).add hZ)
  have hnum : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ ↦ affineNumerator q.1⁻¹ 0 q.2) p :=
    hcommon.add (contDiffAt_const.mul (contDiffAt_const.sub hZ))
  have hden : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ ↦ affineDenominator q.1⁻¹ 0 q.2) p :=
    hcommon.add (contDiffAt_const.mul (contDiffAt_const.sub hZ))
  exact (contDiffAt_complex_div hnum hden
    (affineDenominator_ne_zero p.1⁻¹ 0 (inv_pos.mpr hs) hp.2)).contDiffWithinAt

/-- The actual relative map as the positive physical sewing parameter varies. -/
def cyclicCollarSewingFamily {n m : ℕ} (root : PolygonDomain (n + 2)) (i : Fin (n + 3))
    (child : PolygonDomain (m + 2)) (p : ℝ × ℂ) : ℂ :=
  if hs : 0 < p.1 then (cyclicCollarSewingGauge root i child p.1 hs).toFun p.2 else p.2

theorem cyclicCollarSewingFamily_eq {n m : ℕ} (root : PolygonDomain (n + 2)) (i : Fin (n + 3))
    (child : PolygonDomain (m + 2)) (p : ℝ × ℂ) (hs : 0 < p.1) :
    cyclicCollarSewingFamily root i child p = (cyclicCollarSewingGauge root i child p.1 hs).toFun p.2 := by
  rw [cyclicCollarSewingFamily, dite_eq_left hs]

theorem cyclicCollarSewingFamily_contDiffOn {n m : ℕ} (root : PolygonDomain (n + 2)) (i : Fin (n + 3))
    (child : PolygonDomain (m + 2)) :
    ContDiffOn ℝ ∞ (cyclicCollarSewingFamily root i child) (Ioi (0 : ℝ) ×ˢ closedDisc) := by
  let H := (cyclicCollarGauge child 0).trans neckReverse
  let G := (cyclicCollarGauge root i).symm
  let S : Set (ℝ × ℂ) := Ioi 0 ×ˢ closedDisc
  let Q (p : ℝ × ℂ) := (p.1, H.toFun p.2)
  have hQ : ContDiffOn ℝ ∞ Q S := contDiffOn_fst.prodMk
    (H.contDiffOn_closedDisc.comp contDiffOn_snd (fun _ hp ↦ hp.2))
  have hQS : MapsTo Q S S := fun _ hp ↦ ⟨hp.1, H.mapsTo_closed hp.2⟩
  have hmid := reciprocalDilationFormula_contDiffOn.comp hQ hQS
  have hclosed : MapsTo (reciprocalDilationFormula ∘ Q) S closedDisc := by
    intro p hp
    rw [comp_apply, reciprocalDilationFormula_eq (Q p) (hQS hp).1 (hQS hp).2]
    exact (inverseDilation p.1 hp.1).gauge.mapsTo_closed (H.mapsTo_closed hp.2)
  apply (G.contDiffOn_closedDisc.comp hmid hclosed).congr
  intro p hp
  rw [cyclicCollarSewingFamily_eq root i child p hp.1, comp_apply, comp_apply,
    reciprocalDilationFormula_eq (Q p) (hQS hp).1 (hQS hp).2]
  rfl

/-- Pullback of the shared Hamiltonian form with arbitrary parameter and source tangents. -/
theorem cyclicCollarSewingFamily_neckForm {M : Type} {n m : ℕ} (H : ℝ × M → ℝ)
    (root : PolygonDomain (n + 2)) (i : Fin (n + 3)) (hi : i ≠ 0)
    (child : PolygonDomain (m + 2)) {p : ℝ × ℂ}
    (hp : p ∈ Ioi (0 : ℝ) ×ˢ cyclicCollarNeckSurface child 0) (v : ℝ × ℂ) (x : M) :
    let U := Ioi (0 : ℝ) ×ˢ cyclicCollarNeckSurface child 0
    let F := cyclicCollarSewingFamily root i child
    cyclicCollarNeckForm H root i (F p) (fderivWithin ℝ F U p v) x =
      cyclicCollarNeckForm H child 0 p.2 v.2 x := by
  let U := Ioi (0 : ℝ) ×ˢ cyclicCollarNeckSurface child 0
  let F := cyclicCollarSewingFamily root i child
  have huniq : UniqueDiffOn ℝ U := isOpen_Ioi.uniqueDiffOn.prod (cyclicCollarNeckSurface_uniqueDiffOn child 0)
  have hF : ContDiffOn ℝ ∞ F U := (cyclicCollarSewingFamily_contDiffOn root i child).mono (fun _ h ↦ ⟨h.1, h.2.1⟩)
  have hmap : MapsTo F U (cyclicCollarNeckSurface root i) := by
    intro q hq
    change cyclicCollarSewingFamily root i child q ∈ _
    rw [cyclicCollarSewingFamily_eq root i child q hq.1]
    exact cyclicCollarSewingGauge_mapsTo_neckSurface root i hi child q.1 hq.1 hq.2
  have ht : EqOn (cyclicCollarNeckTime root i ∘ F) (cyclicCollarNeckTime child 0 ∘ Prod.snd) U := by
    intro q hq
    change cyclicCollarNeckTime root i (cyclicCollarSewingFamily root i child q) = _
    rw [cyclicCollarSewingFamily_eq root i child q hq.1]
    exact cyclicCollarSewingGauge_neckTime root i hi child q.1 hq.1 hq.2
  exact cyclicCollarNeckForm_pullback_of_eq H root i child 0 hp (huniq p hp)
    ((hF p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.hasFDerivWithinAt hmap (fun _ h ↦ h.2) ht v x

private theorem cyclicCollarTimeFrame_endChart {n : ℕ} (d : PolygonDomain (n + 2))
    (i : Fin (n + 3)) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    (cyclicCollarTimeFrame d i).toFun ((cyclicEndChart d i).toFun q) = (canonicalEndChart (baseIndex i)).toFun q := by
  let b := baseIndex i
  let G := cyclicCollarGauge d i
  let w := (canonicalEndChart b).toFun q
  have hq' : q ∈ endHalfStrip (decide (b = 0)) := (decide_eq_decide.mpr (baseIndex_output i)).symm ▸ hq
  have hw : w ∈ closedDisc := ((canonicalEndChart b).mapsTo_surface hq').1
  have hG : G.toFun ((cyclicEndChart d i).toFun q) = (baseGauge b).toFun w := by
    rw [cyclicEndChart_apply]
    exact G.inverse.2 ((baseGauge b).mapsTo_closed hw)
  by_cases hi : i = 0
  · rw [cyclicCollarTimeFrame, ite_eq_left hi]
    change G.toFun ((cyclicEndChart d i).toFun q) = w
    rw [hG, (show b = 0 from (baseIndex_output i).2 hi), baseGauge, ite_eq_left rfl]
    rfl
  · rw [cyclicCollarTimeFrame, ite_eq_right hi]
    change neckReverse.toFun (G.toFun ((cyclicEndChart d i).toFun q)) = w
    have hb : b = 1 := by simp [b, baseIndex, hi]
    rw [hG, hb, baseGauge, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), neckReverse_apply]
    change -((-1) * w) = w
    rw [neg_one_mul, neg_neg]

theorem cyclicEndChart_mapsTo_neckSurface {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) :
    MapsTo (cyclicEndChart d i).toFun (endHalfStrip (decide (i = 0))) (cyclicCollarNeckSurface d i) := by
  intro q hq
  refine ⟨((cyclicEndChart d i).mapsTo_surface hq).1, ?_⟩
  rw [cyclicCollarTimeFrame_endChart d i hq]
  exact (canonicalEndChart (baseIndex i)).mapsTo_surface ((decide_eq_decide.mpr (baseIndex_output i)).symm ▸ hq)

private theorem canonicalUpperCoordinate_eq (z : ℂ) : unaryUpperCoordinate canonicalDomain z = fromDisc z := by
  have h : normalizedInput canonicalDomain = -1 := by simp [normalizedInput]
  simp [unaryUpperCoordinate, h, fromDisc]

theorem cyclicCollarNeckTime_endChart {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3))
    {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    cyclicCollarNeckTime d i ((cyclicEndChart d i).toFun q) = q.2 := by
  let b := baseIndex i
  have hq' : q ∈ endHalfStrip (decide (b = 0)) := (decide_eq_decide.mpr (baseIndex_output i)).symm ▸ hq
  rw [cyclicCollarNeckTime, comp_apply, cyclicCollarTimeFrame_endChart d i hq, unaryTime, unaryStripCoordinate,
    canonicalUpperCoordinate_eq]
  change (Complex.equivRealProdCLM (stripLog (inverseCayley ((canonicalEndChart b).toFun q)))).2 = q.2
  rw [standardEnd_inverseCayley b hq', stripLog_stripExp (show (q.1 + endOffset b, q.2) ∈ closedStrip from hq'.2)]
  unfold Floer.stripPoint
  simp

/-- The chosen half-strip pulls the actual source form back to `H(t) dt`. -/
theorem cyclicCollarNeckForm_endChart {M : Type} {n : ℕ} (H : ℝ × M → ℝ)
    (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) (x : M) :
    cyclicCollarNeckForm H d i ((cyclicEndChart d i).toFun q)
      (fderivWithin ℝ (cyclicEndChart d i).toFun (endHalfStrip (decide (i = 0))) q v) x =
      v.2 * H (q.2, x) := by
  let A := cyclicEndChart d i
  let S := endHalfStrip (decide (i = 0))
  have hTs := cyclicCollarNeckTime_contDiffWithinAt d i (cyclicEndChart_mapsTo_neckSurface d i hq)
  have hT := (hTs.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hA := ((A.smooth q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hmap : MapsTo A.toFun S closedDisc := fun _ hz ↦ (A.mapsTo_surface hz).1
  have ht : EqOn (cyclicCollarNeckTime d i ∘ A.toFun) Prod.snd S := fun _ hz ↦ cyclicCollarNeckTime_endChart d i hz
  have hU := uniqueDiffOn_endHalfStrip _ q hq
  have hcomp := ((hT.comp q hA hmap).congr' ht.symm hq).fderivWithin hU
  have hSnd : fderivWithin ℝ (Prod.snd : ℝ × ℝ → ℝ) S q = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt.fderivWithin hU
  rw [hSnd] at hcomp
  have hd := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L v) hcomp.symm
  simp only [ContinuousLinearMap.comp_apply] at hd
  change _ = v.2 at hd
  change cyclicCollarNeckForm H d i (A.toFun q) (fderivWithin ℝ A.toFun S q v) x = _
  rw [cyclicCollarNeckForm, cyclicCollarNeckTime_endChart d i hq, hd]

end JainFirst.NativeInterface.V2
