module

public import JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.TrianglePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.V4.Coherence
public import JainFirst.Floer.V4.RelativeRescaling
import JainFirst.Floer.UnaryStripTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# A four-pointed disc obtained by sewing two normalized triangles

The root first input is the internal flag. In real inverse Cayley coordinates the
root marks are `∞, a, b`; the child inclusion acts by `y ↦ a + s * (y - a)`.
The four parent marks are `∞, a, a + s * (b - a), b` in that exact order.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped BigOperators ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

private abbrev α : ℝ := 2 * Real.pi / 3
private abbrev β : ℝ := 4 * Real.pi / 3
private def a : ℝ := boundaryCayleyCoordinate α
private def b : ℝ := boundaryCayleyCoordinate β

private theorem α_mem : α ∈ Ioo 0 (2 * Real.pi) := by
  unfold α
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem β_mem : β ∈ Ioo 0 (2 * Real.pi) := by
  unfold β
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem a_lt_b : a < b :=
  strictMonoOn_boundaryCayleyCoordinate α_mem β_mem (by unfold α β; linarith [Real.pi_pos])

private theorem boundaryCayleyAngle_a : boundaryCayleyAngle a = α := boundaryCayleyAngle_coordinate α_mem
private theorem boundaryCayleyAngle_b : boundaryCayleyAngle b = β := boundaryCayleyAngle_coordinate β_mem

private def realCayley (x : ℝ) : ℂ := cayley (x : ℂ)

private theorem phase_boundaryCayleyAngle (x : ℝ) : phase (boundaryCayleyAngle x) = realCayley x := by
  rw [phase_eq_cayley (boundaryCayleyAngle_mem x), boundaryCayleyCoordinate_angle]
  rfl

private theorem triangle_puncture_0 : normalizedTriangle.puncture 0 = 1 := by
  change phase 0 = 1
  simp [phase]

private theorem triangle_puncture_1 : normalizedTriangle.puncture 1 = realCayley a :=
  phase_eq_cayley α_mem

private theorem triangle_puncture_2 : normalizedTriangle.puncture 2 = realCayley b :=
  phase_eq_cayley β_mem

/-- The normalized four-pointed disc with the third puncture at inverse Cayley
coordinate `x`, strictly between the two fixed finite punctures. -/
private def oneNodeQuadrilateral (x : ℝ) (hx : x ∈ Ioo a b) : Domain 3 where
  angle := ![0, α, boundaryCayleyAngle x, β]
  angle_nonneg := by
    intro i
    fin_cases i
    · exact le_rfl
    · exact α_mem.1.le
    · exact (boundaryCayleyAngle_mem x).1.le
    · exact β_mem.1.le
  angle_lt := by
    intro i
    fin_cases i
    · exact Real.two_pi_pos
    · exact α_mem.2
    · exact (boundaryCayleyAngle_mem x).2
    · exact β_mem.2
  ordered := by
    have hleft : α < boundaryCayleyAngle x := boundaryCayleyAngle_a ▸ strictMono_boundaryCayleyAngle hx.1
    have hright : boundaryCayleyAngle x < β := boundaryCayleyAngle_b ▸ strictMono_boundaryCayleyAngle hx.2
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith [α_mem.1, β_mem.1, Real.pi_pos]

private theorem quadrilateral_mem (x : ℝ) (hx : x ∈ Ioo a b) :
    oneNodeQuadrilateral x hx ∈ NormalizedDomain 3 := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  have h : i = 1 := Fin.ext hi
  subst i
  rfl

private theorem quadrilateral_puncture_0 (x : ℝ) (hx : x ∈ Ioo a b) :
    (oneNodeQuadrilateral x hx).puncture 0 = 1 := triangle_puncture_0

private theorem quadrilateral_puncture_1 (x : ℝ) (hx : x ∈ Ioo a b) :
    (oneNodeQuadrilateral x hx).puncture 1 = realCayley a := triangle_puncture_1

private theorem quadrilateral_puncture_2 (x : ℝ) (hx : x ∈ Ioo a b) :
    (oneNodeQuadrilateral x hx).puncture 2 = realCayley x := phase_boundaryCayleyAngle x

private theorem quadrilateral_puncture_3 (x : ℝ) (hx : x ∈ Ioo a b) :
    (oneNodeQuadrilateral x hx).puncture 3 = realCayley b := triangle_puncture_2

private theorem phase_add_turn (θ : ℝ) : phase (θ + 2 * Real.pi) = phase θ :=
  congrArg Subtype.val (Circle.exp_add_two_pi θ)

private theorem phase_image_realCayley (U : Set ℝ) (hU : U ⊆ Ioo 0 (2 * Real.pi)) :
    phase '' U = realCayley '' (boundaryCayleyAngle ⁻¹' U) := by
  ext z
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨boundaryCayleyCoordinate θ, by simpa [boundaryCayleyAngle_coordinate (hU hθ)] using hθ,
      (phase_eq_cayley (hU hθ)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨boundaryCayleyAngle x, hx, phase_boundaryCayleyAngle x⟩

private theorem phase_side_wrap (θ : ℝ) :
    phase '' Ioo (θ - 2 * Real.pi) 0 = phase '' Ioo θ (2 * Real.pi) := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + 2 * Real.pi, ⟨by linarith [ht.1], by linarith [ht.2]⟩, phase_add_turn t⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - 2 * Real.pi, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simpa only [sub_add_cancel] using (phase_add_turn (t - 2 * Real.pi)).symm

private theorem phase_image_from_zero {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    phase '' Ioo 0 θ = realCayley '' Iio (boundaryCayleyCoordinate θ) := by
  rw [phase_image_realCayley _ (Ioo_subset_Ioo_right hθ.2.le)]
  congr 1
  ext x
  change (0 < boundaryCayleyAngle x ∧ boundaryCayleyAngle x < θ) ↔ x < boundaryCayleyCoordinate θ
  conv_lhs => rw [← boundaryCayleyAngle_coordinate hθ]
  simp only [(boundaryCayleyAngle_mem x).1, true_and, strictMono_boundaryCayleyAngle.lt_iff_lt]

private theorem phase_image_to_turn {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    phase '' Ioo (θ - 2 * Real.pi) 0 = realCayley '' Ioi (boundaryCayleyCoordinate θ) := by
  rw [phase_side_wrap, phase_image_realCayley _ (Ioo_subset_Ioo_left hθ.1.le)]
  congr 1
  ext x
  change (θ < boundaryCayleyAngle x ∧ boundaryCayleyAngle x < 2 * Real.pi) ↔ boundaryCayleyCoordinate θ < x
  conv_lhs => rw [← boundaryCayleyAngle_coordinate hθ]
  simp only [(boundaryCayleyAngle_mem x).2, and_true, strictMono_boundaryCayleyAngle.lt_iff_lt]

private theorem phase_image_between {θ η : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi))
    (hη : η ∈ Ioo 0 (2 * Real.pi)) :
    phase '' Ioo θ η = realCayley '' Ioo (boundaryCayleyCoordinate θ)
      (boundaryCayleyCoordinate η) := by
  rw [phase_image_realCayley _ (Ioo_subset_Ioo hθ.1.le hη.2.le)]
  congr 1
  ext x
  change (θ < boundaryCayleyAngle x ∧ boundaryCayleyAngle x < η) ↔
    (boundaryCayleyCoordinate θ < x ∧ x < boundaryCayleyCoordinate η)
  conv_lhs => rw [← boundaryCayleyAngle_coordinate hθ, ← boundaryCayleyAngle_coordinate hη]
  rw [strictMono_boundaryCayleyAngle.lt_iff_lt, strictMono_boundaryCayleyAngle.lt_iff_lt]

private theorem triangle_side_0 : normalizedTriangle.side 0 = realCayley '' Ioi b :=
  phase_image_to_turn β_mem

private theorem triangle_side_1 : normalizedTriangle.side 1 = realCayley '' Iio a :=
  phase_image_from_zero α_mem

private theorem triangle_side_2 : normalizedTriangle.side 2 = realCayley '' Ioo a b :=
  phase_image_between α_mem β_mem

private theorem quadrilateral_side_0 (x : ℝ) (hx : x ∈ Ioo a b) :
    (oneNodeQuadrilateral x hx).side 0 = realCayley '' Ioi b := triangle_side_0

private theorem quadrilateral_side_1 (x : ℝ) (hx : x ∈ Ioo a b) :
    (oneNodeQuadrilateral x hx).side 1 = realCayley '' Iio a := triangle_side_1

private theorem quadrilateral_side_2 (x : ℝ) (hx : x ∈ Ioo a b) :
    (oneNodeQuadrilateral x hx).side 2 = realCayley '' Ioo a x := by
  change phase '' Ioo α (boundaryCayleyAngle x) = _
  rw [phase_image_between α_mem (boundaryCayleyAngle_mem x), boundaryCayleyCoordinate_angle]
  rfl

private theorem quadrilateral_side_3 (x : ℝ) (hx : x ∈ Ioo a b) :
    (oneNodeQuadrilateral x hx).side 3 = realCayley '' Ioo x b := by
  change phase '' Ioo (boundaryCayleyAngle x) β = _
  rw [phase_image_between (boundaryCayleyAngle_mem x) β_mem, boundaryCayleyCoordinate_angle]
  rfl

private def inverseCayley (z : ℂ) : ℂ := I * (1 + z) / (1 - z)

private theorem inverseCayley_im_nonneg {z : ℂ} (hz : z ∈ closedDisc) (h1 : z ≠ 1) :
    0 ≤ (inverseCayley z).im :=
  bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo ⟨hz, h1⟩

private theorem cayley_inverseCayley {z : ℂ} (h1 : z ≠ 1) :
    cayley (inverseCayley z) = z := (sub_I_div_add_I_inverse h1).2

private theorem inverseCayley_cayley {z : ℂ} (h : 0 ≤ z.im) :
    inverseCayley (cayley z) = z := I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg h)

private theorem affine_im_nonneg (u : ℝ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ ((u : ℂ) + (s : ℂ) * (z - u)).im := by
  simpa only [add_im, ofReal_im, mul_im, sub_im, ofReal_re, sub_zero, zero_mul, add_zero,
    zero_add] using mul_nonneg hs hz

/-- The child gauge is the positive affine map in the upper half-plane, extended
across its point at infinity as an actual disc automorphism. -/
def oneNodeChildGauge (s : ℝ) (hs : 0 < s) : DiscAutomorphism :=
  (scaleDisc s hs).trans (translateDisc (a - s * a))

private theorem childGauge_one (s : ℝ) (hs : 0 < s) :
    (oneNodeChildGauge s hs).toFun 1 = 1 := by
  simp only [oneNodeChildGauge, DiscAutomorphism.trans, comp_apply, scaleDisc_one,
    translateDisc_one]

private theorem childGauge_inv_one (s : ℝ) (hs : 0 < s) :
    (oneNodeChildGauge s hs).invFun 1 = 1 := by
  have h := (oneNodeChildGauge s hs).inverse.1 (show (1 : ℂ) ∈ closedDisc by simp)
  rwa [childGauge_one] at h

private theorem childGauge_cayley (s : ℝ) (hs : 0 < s) {z : ℂ} (hz : 0 ≤ z.im) :
    (oneNodeChildGauge s hs).toFun (cayley z) =
      cayley ((a : ℂ) + (s : ℂ) * (z - a)) := by
  have hne : cayley z ≠ 1 := fun h ↦ (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hz).2 h
  have hIm : 0 ≤ ((s : ℂ) * z).im := by
    simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using mul_nonneg hs.le hz
  simp only [oneNodeChildGauge, DiscAutomorphism.trans, comp_apply, scaleDisc_eq_cayley s hs hne]
  change (translateDisc (a - s * a)).toFun (cayley ((s : ℂ) * inverseCayley (cayley z))) = _
  rw [inverseCayley_cayley hz]
  unfold cayley
  rw [translateDisc_cayley _ hIm]
  push_cast
  congr 2 <;> ring

private theorem childGauge_realCayley (s : ℝ) (hs : 0 < s) (x : ℝ) :
    (oneNodeChildGauge s hs).toFun (realCayley x) = realCayley (a + s * (x - a)) := by
  simpa only [realCayley, ofReal_add, ofReal_mul, ofReal_sub] using
    childGauge_cayley s hs (z := (x : ℂ)) (by simp)

private theorem childGauge_inv_cayley (s : ℝ) (hs : 0 < s) {z : ℂ} (hz : 0 ≤ z.im) :
    (oneNodeChildGauge s hs).invFun (cayley z) =
      cayley ((a : ℂ) + (z - a) / (s : ℂ)) := by
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hEq : (a : ℂ) + (z - a) / (s : ℂ) = (a : ℂ) + ((s⁻¹ : ℝ) : ℂ) * (z - a) := by
    push_cast
    rw [div_eq_mul_inv, mul_comm ((s : ℂ)⁻¹)]
  have hIm : 0 ≤ ((a : ℂ) + (z - a) / (s : ℂ)).im := by
    rw [hEq]
    exact affine_im_nonneg a (inv_nonneg.mpr hs.le) hz
  have H := childGauge_cayley s hs hIm
  have hundo : (a : ℂ) + (s : ℂ) * ((a : ℂ) + (z - a) / (s : ℂ) - a) = z := by
    field_simp [hsC]
    ring
  rw [hundo] at H
  rw [← H]
  exact (oneNodeChildGauge s hs).inverse.1 (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hIm).1

private theorem childGauge_apply (s : ℝ) (hs : 0 < s) {z : ℂ} (hz : z ∈ closedDisc)
    (h1 : z ≠ 1) : (oneNodeChildGauge s hs).toFun z =
      cayley ((a : ℂ) + (s : ℂ) * (inverseCayley z - a)) := by
  have h := childGauge_cayley s hs (inverseCayley_im_nonneg hz h1)
  rwa [cayley_inverseCayley h1] at h

private def separation : ℝ := b - a

private theorem separation_pos : 0 < separation := sub_pos.mpr a_lt_b

private def movingMark (s : ℝ) : ℝ := a + s * separation

private theorem movingMark_mem {s : ℝ} (hs : 0 < s) (hlim : s < 1) :
    movingMark s ∈ Ioo a b := by
  refine ⟨lt_add_of_pos_right _ (mul_pos hs separation_pos), ?_⟩
  have h := mul_lt_mul_of_pos_right hlim separation_pos
  unfold movingMark separation at *
  linarith

private def gluedQuadrilateral (s : ℝ) (hs : 0 < s) (hlim : s < 1) : Domain 3 :=
  oneNodeQuadrilateral (movingMark s) (movingMark_mem hs hlim)

/-- The inherited brane labels, indexed after each puncture. The root's first
input is replaced by the child's two ordered inputs. -/
def oneNodeParentLabels {O : Type} (X Y : Fin 3 → O) : Fin 4 → O :=
  ![X 0, Y 1, X 1, X 2]

/-- The first root input is attached to the output of the second triangle. -/
@[expose] def oneNodeTree {O : Type} (X Y : Fin 3 → O) : DomainTree O where
  edges := 1
  arity := fun _ ↦ 2
  domain := fun _ ↦ normalizedTriangle
  labels := ![X, Y]
  parent := fun _ ↦ 0
  slot := fun _ ↦ 0

theorem oneNodeTree_valid {O : Type} (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2) : (oneNodeTree X Y).Valid := by
  refine ⟨fun _ ↦ le_rfl, ?_, ?_, ?_⟩
  · intro e
    exact Fin.succ_pos (n := 1) e
  · intro e f _ _
    exact Subsingleton.elim (α := Fin 1) e f
  · intro e
    fin_cases e
    exact ⟨hleft, hright⟩

private def rootCluster : Fin 4 → Fin 3 := ![0, 1, 1, 2]

private def childCluster : Fin 4 → Fin 3 := ![0, 1, 2, 0]

private theorem rootCluster_surjective : Surjective rootCluster := by
  intro i
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩

private theorem childCluster_surjective : Surjective childCluster := by
  intro i
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private theorem movingMark_tendsto {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun k ↦ movingMark (s k)) atTop (𝓝 a) := by
  simpa only [movingMark, zero_mul, add_zero] using
    (tendsto_const_nhds (x := a)).add (hs.mul_const separation)

private theorem continuousAt_realCayley (x : ℝ) : ContinuousAt realCayley x := by
  unfold realCayley cayley
  have hne : (x : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  fun_prop

private theorem root_componentLimit {O : Type} (X Y : Fin 3 → O) (s : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (hlim : ∀ k, s k < 1) (hzero : Tendsto s atTop (𝓝 0)) :
    Floer.V4.ComponentLimit (oneNodeParentLabels X Y) X
      (fun k ↦ gluedQuadrilateral (s k) (hs k) (hlim k)) normalizedTriangle
      (fun _ ↦ DiscAutomorphism.refl) rootCluster := by
  refine ⟨rootCluster_surjective, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · change Tendsto (fun k ↦ (gluedQuadrilateral (s k) (hs k) (hlim k)).puncture 0) atTop
        (𝓝 (normalizedTriangle.puncture 0))
      simpa only [gluedQuadrilateral, quadrilateral_puncture_0, triangle_puncture_0] using
        (tendsto_const_nhds (x := (1 : ℂ)))
    · change Tendsto (fun k ↦ (gluedQuadrilateral (s k) (hs k) (hlim k)).puncture 1) atTop
        (𝓝 (normalizedTriangle.puncture 1))
      simpa only [gluedQuadrilateral, quadrilateral_puncture_1, triangle_puncture_1] using
        (tendsto_const_nhds (x := realCayley a))
    · change Tendsto (fun k ↦ (gluedQuadrilateral (s k) (hs k) (hlim k)).puncture 2) atTop
        (𝓝 (normalizedTriangle.puncture 1))
      simpa only [gluedQuadrilateral, quadrilateral_puncture_2, triangle_puncture_1, Function.comp_def] using
        (continuousAt_realCayley a).tendsto.comp (movingMark_tendsto hzero)
    · change Tendsto (fun k ↦ (gluedQuadrilateral (s k) (hs k) (hlim k)).puncture 3) atTop
        (𝓝 (normalizedTriangle.puncture 2))
      simpa only [gluedQuadrilateral, quadrilateral_puncture_3, triangle_puncture_2] using
        (tendsto_const_nhds (x := realCayley b))
  · intro i z hz
    fin_cases i
    · change z ∈ normalizedTriangle.side 0 at hz
      rw [triangle_side_0] at hz
      filter_upwards with k
      refine ⟨0, ?_, rfl⟩
      change z ∈ (gluedQuadrilateral (s k) (hs k) (hlim k)).side 0
      simpa only [gluedQuadrilateral, quadrilateral_side_0] using hz
    · change z ∈ normalizedTriangle.side 1 at hz
      rw [triangle_side_1] at hz
      filter_upwards with k
      refine ⟨1, ?_, rfl⟩
      change z ∈ (gluedQuadrilateral (s k) (hs k) (hlim k)).side 1
      simpa only [gluedQuadrilateral, quadrilateral_side_1] using hz
    · change z ∈ normalizedTriangle.side 2 at hz
      rw [triangle_side_2] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      filter_upwards [(movingMark_tendsto hzero).eventually (Iio_mem_nhds hx.1)] with k hk
      refine ⟨3, ?_, rfl⟩
      change realCayley x ∈ (gluedQuadrilateral (s k) (hs k) (hlim k)).side 3
      rw [gluedQuadrilateral, quadrilateral_side_3]
      exact ⟨x, ⟨hk, hx.2⟩, rfl⟩

private def inverseFormula (w : ℝ × ℂ) : ℂ :=
  ((w.1 : ℂ) * ((a : ℂ) - I) + (w.2 - a)) /
    ((w.1 : ℂ) * ((a : ℂ) + I) + (w.2 - a))

private theorem childGauge_inv_clear (s : ℝ) (hs : 0 < s) {z : ℂ} (hz : 0 ≤ z.im) :
    (oneNodeChildGauge s hs).invFun (cayley z) = inverseFormula (s, z) := by
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hcancel : (s : ℂ) * ((z - a) / (s : ℂ)) = z - a := mul_div_cancel₀ _ hsC
  have htop : (s : ℂ) * ((a : ℂ) + (z - a) / (s : ℂ) - I) =
      (s : ℂ) * ((a : ℂ) - I) + (z - a) := by linear_combination hcancel
  have hbottom : (s : ℂ) * ((a : ℂ) + (z - a) / (s : ℂ) + I) =
      (s : ℂ) * ((a : ℂ) + I) + (z - a) := by linear_combination hcancel
  rw [childGauge_inv_cayley s hs hz, inverseFormula, cayley]
  simp only [← htop, ← hbottom, mul_div_mul_left _ _ hsC]

private theorem inverseFormula_zero {z : ℂ} (hz : z ≠ (a : ℂ)) :
    inverseFormula (0, z) = 1 := by
  simp [inverseFormula, sub_ne_zero.mpr hz]

private theorem inverseFormula_continuousAt {z : ℂ} (hz : z ≠ (a : ℂ)) :
    ContinuousAt inverseFormula (0, z) := by
  unfold inverseFormula
  have hden : ((0 : ℝ) : ℂ) * ((a : ℂ) + I) + (z - a) ≠ 0 := by
    simpa only [ofReal_zero, zero_mul, zero_add] using sub_ne_zero.mpr hz
  fun_prop

private theorem child_componentLimit {O : Type} (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2) (s : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (hlim : ∀ k, s k < 1) (hzero : Tendsto s atTop (𝓝 0)) :
    Floer.V4.ComponentLimit (oneNodeParentLabels X Y) Y
      (fun k ↦ gluedQuadrilateral (s k) (hs k) (hlim k)) normalizedTriangle
      (fun k ↦ oneNodeChildGauge (s k) (hs k)) childCluster := by
  refine ⟨childCluster_surjective, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · change Tendsto (fun k ↦ (oneNodeChildGauge (s k) (hs k)).invFun
        ((gluedQuadrilateral (s k) (hs k) (hlim k)).puncture 0)) atTop
        (𝓝 (normalizedTriangle.puncture 0))
      simpa only [gluedQuadrilateral, quadrilateral_puncture_0, triangle_puncture_0,
        childGauge_inv_one] using (tendsto_const_nhds (x := (1 : ℂ)))
    · change Tendsto (fun k ↦ (oneNodeChildGauge (s k) (hs k)).invFun
        ((gluedQuadrilateral (s k) (hs k) (hlim k)).puncture 1)) atTop
        (𝓝 (normalizedTriangle.puncture 1))
      simpa only [gluedQuadrilateral, quadrilateral_puncture_1, triangle_puncture_1,
        realCayley, childGauge_inv_cayley _ _ (show 0 ≤ ((a : ℝ) : ℂ).im by simp),
        sub_self, zero_div, add_zero] using (tendsto_const_nhds (x := realCayley a))
    · change Tendsto (fun k ↦ (oneNodeChildGauge (s k) (hs k)).invFun
        ((gluedQuadrilateral (s k) (hs k) (hlim k)).puncture 2)) atTop
        (𝓝 (normalizedTriangle.puncture 2))
      refine (tendsto_const_nhds (x := normalizedTriangle.puncture 2)).congr fun k ↦ ?_
      rw [gluedQuadrilateral, quadrilateral_puncture_2, triangle_puncture_2]
      have hp : realCayley b ∈ closedDisc := by
        rw [← triangle_puncture_2]
        exact sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary 2)
      have h := (oneNodeChildGauge (s k) (hs k)).inverse.1 hp
      simpa only [childGauge_realCayley, movingMark, separation] using h.symm
    · change Tendsto (fun k ↦ (oneNodeChildGauge (s k) (hs k)).invFun
        ((gluedQuadrilateral (s k) (hs k) (hlim k)).puncture 3)) atTop
        (𝓝 (normalizedTriangle.puncture 0))
      have hba : (b : ℂ) ≠ (a : ℂ) := by exact_mod_cast a_lt_b.ne'
      have h := (inverseFormula_continuousAt hba).tendsto.comp
        (hzero.prodMk_nhds (tendsto_const_nhds (x := (b : ℂ))))
      simpa only [gluedQuadrilateral, quadrilateral_puncture_3, triangle_puncture_0,
        realCayley, childGauge_inv_clear _ _ (show 0 ≤ ((b : ℝ) : ℂ).im by simp),
        inverseFormula_zero hba, Function.comp_def] using h
  · intro i z hz
    fin_cases i
    · change z ∈ normalizedTriangle.side 0 at hz
      rw [triangle_side_0] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hxb : b < x := hx
      have hxlim : Tendsto (fun k ↦ a + s k * (x - a)) atTop (𝓝 a) := by
        simpa only [zero_mul, add_zero] using
          (tendsto_const_nhds (x := a)).add (hzero.mul_const (x - a))
      filter_upwards [hxlim.eventually (Iio_mem_nhds a_lt_b)] with k hk
      refine ⟨3, ?_, hright⟩
      change (oneNodeChildGauge (s k) (hs k)).toFun (realCayley x) ∈
        (gluedQuadrilateral (s k) (hs k) (hlim k)).side 3
      rw [gluedQuadrilateral, quadrilateral_side_3, childGauge_realCayley]
      exact ⟨_, ⟨by unfold movingMark separation; linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxb a) (hs k)],
        hk⟩, rfl⟩
    · change z ∈ normalizedTriangle.side 1 at hz
      rw [triangle_side_1] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      filter_upwards with k
      refine ⟨1, ?_, hleft⟩
      change (oneNodeChildGauge (s k) (hs k)).toFun (realCayley x) ∈
        (gluedQuadrilateral (s k) (hs k) (hlim k)).side 1
      rw [gluedQuadrilateral, quadrilateral_side_1, childGauge_realCayley]
      exact ⟨_, add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (hs k) (sub_neg.mpr hx)), rfl⟩
    · change z ∈ normalizedTriangle.side 2 at hz
      rw [triangle_side_2] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      filter_upwards with k
      refine ⟨2, ?_, rfl⟩
      change (oneNodeChildGauge (s k) (hs k)).toFun (realCayley x) ∈
        (gluedQuadrilateral (s k) (hs k) (hlim k)).side 2
      rw [gluedQuadrilateral, quadrilateral_side_2, childGauge_realCayley]
      exact ⟨_, ⟨lt_add_of_pos_right _ (mul_pos (hs k) (sub_pos.mpr hx.1)),
        by unfold movingMark separation; linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hx.2 a) (hs k)]⟩, rfl⟩

private def forwardFormula (w : ℝ × ℂ) : ℂ :=
  cayley ((a : ℂ) + (w.1 : ℂ) * (inverseCayley w.2 - a))

private def inverseDiscFormula (w : ℝ × ℂ) : ℂ := inverseFormula (w.1, inverseCayley w.2)

private theorem contour_ne_one {z : ℂ} (hz : z ∈ normalizedTriangle.surface) : z ≠ 1 := by
  intro heq
  exact hz.2 ⟨0, triangle_puncture_0.trans heq.symm⟩

private theorem inverseCayley_continuousAt {z : ℂ} (hz : z ≠ 1) : ContinuousAt inverseCayley z := by
  unfold inverseCayley
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  fun_prop

private theorem inverseCayley_ne_a {z : ℂ} (hz : z ∈ normalizedTriangle.surface) :
    inverseCayley z ≠ (a : ℂ) := by
  intro heq
  apply hz.2
  refine ⟨1, ?_⟩
  rw [triangle_puncture_1, realCayley, ← heq, cayley_inverseCayley (contour_ne_one hz)]

private theorem forwardFormula_zero (z : ℂ) : forwardFormula (0, z) = realCayley a := by
  simp [forwardFormula, realCayley]

private theorem forwardFormula_continuousAt_zero {z : ℂ} (hz : z ≠ 1) :
    ContinuousAt forwardFormula (0, z) := by
  have hcont : ContinuousAt (fun w : ℝ × ℂ ↦ inverseCayley w.2) (0, z) :=
    by
      have hsnd : ContinuousAt (Prod.snd : ℝ × ℂ → ℂ) ((0 : ℝ), z) := continuousAt_snd
      simpa only [Function.comp_def] using (inverseCayley_continuousAt hz).comp hsnd
  have hne : (a : ℂ) + ((0 : ℝ) : ℂ) * (inverseCayley z - a) + I ≠ 0 := by
    simpa only [ofReal_zero, zero_mul, add_zero] using
      add_I_ne_zero_of_im_nonneg (z := (a : ℂ)) (by simp)
  unfold forwardFormula cayley
  fun_prop

private theorem inverseDiscFormula_continuousAt_zero {z : ℂ} (hz : z ∈ normalizedTriangle.surface) :
    ContinuousAt inverseDiscFormula (0, z) := by
  have hsnd : ContinuousAt (Prod.snd : ℝ × ℂ → ℂ) ((0 : ℝ), z) := continuousAt_snd
  have hcoord : ContinuousAt (fun w : ℝ × ℂ ↦ inverseCayley w.2) (0, z) := by
    simpa only [Function.comp_def] using (inverseCayley_continuousAt (contour_ne_one hz)).comp hsnd
  have hpair : ContinuousAt (fun w : ℝ × ℂ ↦ (w.1, inverseCayley w.2)) (0, z) :=
    continuousAt_fst.prodMk hcoord
  unfold inverseDiscFormula
  exact ContinuousAt.comp (f := fun w : ℝ × ℂ ↦ (w.1, inverseCayley w.2))
    (x := ((0 : ℝ), z)) (g := inverseFormula)
    (inverseFormula_continuousAt (inverseCayley_ne_a hz)) hpair

private theorem childGauge_inv_eq_inverseDiscFormula (s : ℝ) (hs : 0 < s) {z : ℂ}
    (hz : z ∈ closedDisc) (h1 : z ≠ 1) :
    (oneNodeChildGauge s hs).invFun z = inverseDiscFormula (s, z) := by
  have h := childGauge_inv_clear s hs (inverseCayley_im_nonneg hz h1)
  rwa [cayley_inverseCayley h1] at h

private theorem tendstoUniformlyOn_of_joint_constant {K : Set ℂ} (hK : IsCompact K)
    {F : ℝ × ℂ → ℂ} {w : ℂ} (hcont : ∀ z ∈ K, ContinuousAt F (0, z))
    (hw : ∀ z ∈ K, F (0, z) = w) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    TendstoUniformlyOn (fun k z ↦ F (s k, z)) (fun _ ↦ w) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hp : Tendsto (fun q : ℕ × ℂ ↦ (s q.1, q.2)) (atTop ×ˢ 𝓝[K] z) (𝓝 (0, z)) :=
    (hs.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have hF := (hcont z hz).tendsto.comp hp
  rw [hw z hz] at hF
  exact (tendsto_const_nhds.prodMk_nhds hF).mono_right (nhds_le_uniformity w)

private theorem childGauge_tendsto_root_node (s : ℕ → ℝ) (hs : ∀ k, 0 < s k)
    (hzero : Tendsto s atTop (𝓝 0)) (K : Set ℂ) (hK : IsCompact K)
    (hKS : K ⊆ normalizedTriangle.surface) :
    TendstoUniformlyOn (fun k ↦ (oneNodeChildGauge (s k) (hs k)).toFun)
      (fun _ ↦ normalizedTriangle.puncture 1) atTop K := by
  rw [triangle_puncture_1]
  refine (tendstoUniformlyOn_of_joint_constant hK
    (fun z hz ↦ forwardFormula_continuousAt_zero (contour_ne_one (hKS hz)))
    (fun z _ ↦ forwardFormula_zero z) hzero).congr (Eventually.of_forall fun k z hz ↦ ?_)
  exact (childGauge_apply (s k) (hs k) (hKS hz).1 (contour_ne_one (hKS hz))).symm

private theorem childGauge_inv_tendsto_child_node (s : ℕ → ℝ) (hs : ∀ k, 0 < s k)
    (hzero : Tendsto s atTop (𝓝 0)) (K : Set ℂ) (hK : IsCompact K)
    (hKS : K ⊆ normalizedTriangle.surface) :
    TendstoUniformlyOn (fun k ↦ (oneNodeChildGauge (s k) (hs k)).invFun)
      (fun _ ↦ normalizedTriangle.puncture 0) atTop K := by
  rw [triangle_puncture_0]
  refine (tendstoUniformlyOn_of_joint_constant hK
    (fun z hz ↦ inverseDiscFormula_continuousAt_zero (hKS hz))
    (fun z hz ↦ inverseFormula_zero (inverseCayley_ne_a (hKS hz))) hzero).congr
    (Eventually.of_forall fun k z hz ↦ ?_)
  exact (childGauge_inv_eq_inverseDiscFormula (s k) (hs k) (hKS hz).1
    (contour_ne_one (hKS hz))).symm

/-- The actual component gauges into the same marked smoothing. -/
def oneNodeGauge (v : Fin 2) (s : ℝ) (hs : 0 < s) : DiscAutomorphism :=
  Fin.cases DiscAutomorphism.refl (fun _ ↦ oneNodeChildGauge s hs) v

private theorem gluedQuadrilateral_treeConformalLimit {O : Type} (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2) (s : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (hlim : ∀ k, s k < 1) (hzero : Tendsto s atTop (𝓝 0)) :
    TreeConformalLimit (oneNodeParentLabels X Y)
      (fun k ↦ gluedQuadrilateral (s k) (hs k) (hlim k)) (oneNodeTree X Y)
      (fun v k ↦ oneNodeGauge v (s k) (hs k)) := by
  refine ⟨oneNodeTree_valid X Y hleft hright, ?_, ?_, ?_⟩
  · simp [oneNodeTree]
  · intro v
    fin_cases v
    · exact ⟨2, 1, rfl, rfl, rootCluster, root_componentLimit X Y s hs hlim hzero⟩
    · exact ⟨2, 1, rfl, rfl, childCluster,
        child_componentLimit X Y hleft hright s hs hlim hzero⟩
  · intro e
    fin_cases e
    exact ⟨childGauge_tendsto_root_node s hs hzero, childGauge_inv_tendsto_child_node s hs hzero⟩

private def parameter (p : SewingParameters 1 0) : ℝ := p.1 0

/-- One positive real direction and no moduli at either triangular vertex. -/
def oneNodeParameter (t : ℝ) : SewingParameters 1 0 := (fun _ ↦ t, fun i ↦ Fin.elim0 i)

private theorem parameter_oneNodeParameter (t : ℝ) : parameter (oneNodeParameter t) = t := rfl

private theorem oneNodeParameter_parameter (p : SewingParameters 1 0) : oneNodeParameter (parameter p) = p := by
  apply Prod.ext
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  · exact Subsingleton.elim _ _

private theorem sewingPositive_iff_parameter (p : SewingParameters 1 0) :
    SewingPositive p ↔ 0 < parameter p := by
  constructor
  · exact fun h ↦ h 0
  · intro h i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact h

/-- A smooth reparametrization puts the entire positive Lean chart source in
`0 < s < 1/4`, the range where the two strip-coordinate cutoffs overlap. -/
def oneNodeScale (t : ℝ) : ℝ := (1 - Real.exp (-t)) / 4

private theorem oneNodeScale_pos {t : ℝ} (ht : 0 < t) : 0 < oneNodeScale t := by
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))) (by norm_num)

private theorem oneNodeScale_lt (t : ℝ) : oneNodeScale t < 1 / 4 := by
  unfold oneNodeScale
  linarith [Real.exp_pos (-t)]

private theorem oneNodeScale_lt_one (t : ℝ) : oneNodeScale t < 1 :=
  (oneNodeScale_lt t).trans (by norm_num)

private theorem oneNodeScale_zero : oneNodeScale 0 = 0 := by simp [oneNodeScale]

private theorem contDiff_oneNodeScale : ContDiff ℝ ∞ oneNodeScale := by
  unfold oneNodeScale
  fun_prop

private theorem continuous_parameter : Continuous parameter :=
  (continuous_apply 0).comp continuous_fst

private def scaleAt (p : SewingParameters 1 0) : ℝ := oneNodeScale (parameter p)

private theorem scaleAt_pos {p : SewingParameters 1 0} (hp : SewingPositive p) : 0 < scaleAt p :=
  oneNodeScale_pos ((sewingPositive_iff_parameter p).mp hp)

private theorem scaleAt_lt (p : SewingParameters 1 0) : scaleAt p < 1 / 4 := oneNodeScale_lt _

private theorem scaleAt_lt_one (p : SewingParameters 1 0) : scaleAt p < 1 := oneNodeScale_lt_one _

private theorem contDiff_scaleAt : ContDiff ℝ ∞ scaleAt :=
  contDiff_oneNodeScale.comp ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_fst)

private theorem scaleAt_zero {p : SewingParameters 1 0} (hp : SewingNodal p) : scaleAt p = 0 := by
  rw [scaleAt, show parameter p = 0 from hp 0, oneNodeScale_zero]

theorem oneNodeParameter_nodal : SewingNodal (oneNodeParameter 0) := fun _ ↦ rfl

/-- Actual smoothed marked domains at positive parameters. The type requires a
value at other parameters, where the smooth-fibre domain is unused. -/
def oneNodeParentDomain (p : SewingParameters 1 0) : Domain 3 := by
  classical
  exact if hp : SewingPositive p then
    gluedQuadrilateral (scaleAt p) (scaleAt_pos hp) (scaleAt_lt_one p)
  else gluedQuadrilateral (1 / 8) (by norm_num) (by norm_num)

private theorem oneNodeParentDomain_pos (p : SewingParameters 1 0) (hp : SewingPositive p) :
    oneNodeParentDomain p = gluedQuadrilateral (scaleAt p) (scaleAt_pos hp) (scaleAt_lt_one p) := by
  unfold oneNodeParentDomain
  rw [dite_eq_left hp]

theorem oneNodeParentDomain_normalized (p : SewingParameters 1 0) :
    oneNodeParentDomain p ∈ NormalizedDomain 3 := by
  unfold oneNodeParentDomain
  split <;> exact quadrilateral_mem _ _

/-- The two gauges associated to a positive sewing parameter. -/
def oneNodeSewingGauge (v : Fin 2) (p : SewingParameters 1 0) : DiscAutomorphism := by
  classical
  exact if hp : SewingPositive p then oneNodeGauge v (scaleAt p) (scaleAt_pos hp) else DiscAutomorphism.refl

/-- Every sequence of positive fibres tending to the single zero parameter has
the prescribed two-triangle conformal limit, with its actual component gauges. -/
theorem oneNodeSewing_treeConformalLimit {O : Type} (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2) (seq : ℕ → SewingParameters 1 0)
    (hseq : ∀ k, SewingPositive (seq k)) (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) :
    TreeConformalLimit (oneNodeParentLabels X Y) (fun k ↦ oneNodeParentDomain (seq k))
      (oneNodeTree X Y) (fun v k ↦ oneNodeSewingGauge v (seq k)) := by
  have hs : Tendsto (fun k ↦ scaleAt (seq k)) atTop (𝓝 0) := by
    have h := (contDiff_scaleAt.continuous.continuousAt (x := oneNodeParameter 0)).tendsto.comp hzero
    simpa only [Function.comp_def, scaleAt_zero oneNodeParameter_nodal] using h
  simpa only [oneNodeParentDomain, oneNodeSewingGauge, dite_eq_left (hseq _)] using
    gluedQuadrilateral_treeConformalLimit X Y hleft hright (fun k ↦ scaleAt (seq k))
      (fun k ↦ scaleAt_pos (hseq k)) (fun k ↦ scaleAt_lt_one (seq k)) hs

private abbrev TotalPoint := SewingParameters 1 0 × ℂ

private def realOffset (z : ℂ) : ℂ := inverseCayley z - (a : ℂ)

private def childDenominator (w : TotalPoint) : ℂ :=
  (a : ℂ) + (scaleAt w.1 : ℂ) * realOffset w.2 + I

private def rootRegion : Set TotalPoint := {w | w.2 ∈ normalizedTriangle.surface ∧
  2 * separation * |scaleAt w.1| < ‖realOffset w.2‖}

private def childRegion : Set TotalPoint := {w | w.2 ∈ normalizedTriangle.surface ∧
  |scaleAt w.1| * ‖realOffset w.2‖ < separation / 2 ∧ childDenominator w ≠ 0}

private def rootThin : Set TotalPoint := rootRegion ∩ {w |
  ‖realOffset w.2‖ ≤ separation / 2 ∨ 2 * separation ≤ ‖realOffset w.2‖ ∨
    ‖inverseCayley w.2 - (b : ℂ)‖ ≤ separation / 8}

private def childThin : Set TotalPoint := childRegion ∩ {w |
  2 * separation ≤ ‖realOffset w.2‖ ∨ ‖realOffset w.2‖ ≤ separation / 8 ∨
    ‖inverseCayley w.2 - (b : ℂ)‖ ≤ separation / 8}

/-- The root and child regions are cut in their respective coordinates. At the
node every point of each punctured triangle is included. The thin sets are the
chosen half-disc end collars restricted to the same regions. -/
def oneNodeSewingPatch {O : Type} (X Y : Fin 3 → O) (v : Fin 2) : SewingPatch O 1 0 3 2 where
  parentLabels := oneNodeParentLabels X Y
  componentLabels := ![X, Y] v
  parentDomain := oneNodeParentDomain
  componentDomain _ := normalizedTriangle
  region := Fin.cases rootRegion (fun _ ↦ childRegion) v
  thin := Fin.cases rootThin (fun _ ↦ childThin) v
  embed := Fin.cases (fun _ z ↦ z) (fun _ p z ↦ forwardFormula (scaleAt p, z)) v

theorem oneNodeSewingPatch_representsVertex {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    RepresentsVertex (oneNodeSewingPatch X Y v) (oneNodeTree X Y) v :=
  ⟨rfl, oneNodeParameter 0, oneNodeParameter_nodal, rfl, fun _ ↦ rfl⟩

theorem oneNodeSewingPatch_thin_subset_region {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    (oneNodeSewingPatch X Y v).thin ⊆ (oneNodeSewingPatch X Y v).region := by
  fin_cases v <;> exact inter_subset_left

theorem oneNodeSewingPatch_nodal_region {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    {p : SewingParameters 1 0} (hp : SewingNodal p) :
    ∀ z ∈ ((oneNodeSewingPatch X Y v).componentDomain p).surface,
      (p, z) ∈ (oneNodeSewingPatch X Y v).region := by
  intro z hz
  fin_cases v
  · change z ∈ normalizedTriangle.surface ∧ 2 * separation * |scaleAt p| < ‖realOffset z‖
    rw [scaleAt_zero hp, abs_zero, mul_zero]
    exact ⟨hz, norm_pos_iff.mpr (sub_ne_zero.mpr (inverseCayley_ne_a hz))⟩
  · change z ∈ normalizedTriangle.surface ∧ |scaleAt p| * ‖realOffset z‖ < separation / 2 ∧
      childDenominator (p, z) ≠ 0
    have hne : (a : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
    simp only [childDenominator, scaleAt_zero hp, ofReal_zero, zero_mul, add_zero, abs_zero]
    exact ⟨hz, half_pos separation_pos, hne⟩

private theorem oneNodeSewingPatch_region_surface {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    {p : SewingParameters 1 0} : {z | (p, z) ∈ (oneNodeSewingPatch X Y v).region} ⊆
      ((oneNodeSewingPatch X Y v).componentDomain p).surface := by
  intro z hz
  fin_cases v <;> exact hz.1

theorem oneNodeSewingPatch_eq_gauge {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    {p : SewingParameters 1 0} (hp : SewingPositive p) :
    EqOn ((oneNodeSewingPatch X Y v).embed p) (oneNodeSewingGauge v p).toFun
      {z | (p, z) ∈ (oneNodeSewingPatch X Y v).region} := by
  intro z hz
  have hsurface : z ∈ normalizedTriangle.surface := oneNodeSewingPatch_region_surface X Y v hz
  fin_cases v
  · simp only [oneNodeSewingGauge, dite_eq_left hp]
    rfl
  · simp only [oneNodeSewingGauge, dite_eq_left hp]
    exact (childGauge_apply (scaleAt p) (scaleAt_pos hp) hsurface.1 (contour_ne_one hsurface)).symm

private theorem childGauge_realOffset (s : ℝ) (hs : 0 < s) {z : ℂ} (hz : z ∈ closedDisc)
    (h1 : z ≠ 1) : realOffset ((oneNodeChildGauge s hs).toFun z) = (s : ℂ) * realOffset z := by
  unfold realOffset
  rw [childGauge_apply s hs hz h1,
    inverseCayley_cayley (affine_im_nonneg a hs.le (inverseCayley_im_nonneg hz h1))]
  ring

private theorem norm_realOffset_realCayley (x : ℝ) : ‖realOffset (realCayley x)‖ = |x - a| := by
  unfold realOffset realCayley
  rw [inverseCayley_cayley (show 0 ≤ ((x : ℝ) : ℂ).im by simp), ← ofReal_sub, norm_real,
    Real.norm_eq_abs]

private theorem rootRegion_mapsTo (p : SewingParameters 1 0) (hp : SewingPositive p) :
    MapsTo id {z | (p, z) ∈ rootRegion} (oneNodeParentDomain p).surface := by
  intro z hz
  refine ⟨hz.1.1, ?_⟩
  rw [oneNodeParentDomain_pos p hp]
  rintro ⟨i, hi⟩
  fin_cases i
  · change (gluedQuadrilateral _ _ _).puncture 0 = z at hi
    exact hz.1.2 ⟨0, by simpa [gluedQuadrilateral, quadrilateral_puncture_0, triangle_puncture_0] using hi⟩
  · change (gluedQuadrilateral _ _ _).puncture 1 = z at hi
    exact hz.1.2 ⟨1, by simpa [gluedQuadrilateral, quadrilateral_puncture_1, triangle_puncture_1] using hi⟩
  · change (gluedQuadrilateral _ _ _).puncture 2 = z at hi
    rw [gluedQuadrilateral, quadrilateral_puncture_2] at hi
    have hcut := hz.2
    change 2 * separation * |scaleAt p| < ‖realOffset z‖ at hcut
    rw [← hi, norm_realOffset_realCayley, movingMark, add_sub_cancel_left,
      abs_of_pos (mul_pos (scaleAt_pos hp) separation_pos), abs_of_pos (scaleAt_pos hp)] at hcut
    nlinarith [mul_pos (scaleAt_pos hp) separation_pos]
  · change (gluedQuadrilateral _ _ _).puncture 3 = z at hi
    exact hz.1.2 ⟨2, by simpa [gluedQuadrilateral, quadrilateral_puncture_3, triangle_puncture_2] using hi⟩

private theorem childRegion_mapsTo (p : SewingParameters 1 0) (hp : SewingPositive p) :
    MapsTo (oneNodeChildGauge (scaleAt p) (scaleAt_pos hp)).toFun
      {z | (p, z) ∈ childRegion} (oneNodeParentDomain p).surface := by
  let f := oneNodeChildGauge (scaleAt p) (scaleAt_pos hp)
  intro z hz
  have hinj := f.inverse.1.injOn
  refine ⟨f.mapsTo_closed hz.1.1, ?_⟩
  rw [oneNodeParentDomain_pos p hp]
  rintro ⟨i, hi⟩
  have hpunc (j : Fin 3) : normalizedTriangle.puncture j ∈ closedDisc :=
    sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary j)
  fin_cases i
  · change (gluedQuadrilateral _ _ _).puncture 0 = f.toFun z at hi
    rw [gluedQuadrilateral, quadrilateral_puncture_0, ← childGauge_one (scaleAt p) (scaleAt_pos hp),
      ← triangle_puncture_0] at hi
    exact hz.1.2 ⟨0, hinj (hpunc 0) hz.1.1 hi⟩
  · change (gluedQuadrilateral _ _ _).puncture 1 = f.toFun z at hi
    have hm : f.toFun (normalizedTriangle.puncture 1) = realCayley a := by
      simp only [f, triangle_puncture_1, childGauge_realCayley, sub_self, mul_zero, add_zero]
    rw [gluedQuadrilateral, quadrilateral_puncture_1, ← hm] at hi
    exact hz.1.2 ⟨1, hinj (hpunc 1) hz.1.1 hi⟩
  · change (gluedQuadrilateral _ _ _).puncture 2 = f.toFun z at hi
    have hm : f.toFun (normalizedTriangle.puncture 2) = realCayley (movingMark (scaleAt p)) := by
      simp only [f, triangle_puncture_2, childGauge_realCayley, movingMark, separation]
    rw [gluedQuadrilateral, quadrilateral_puncture_2, ← hm] at hi
    exact hz.1.2 ⟨2, hinj (hpunc 2) hz.1.1 hi⟩
  · change (gluedQuadrilateral _ _ _).puncture 3 = f.toFun z at hi
    rw [gluedQuadrilateral, quadrilateral_puncture_3] at hi
    have hcut := hz.2.1
    change |scaleAt p| * ‖realOffset z‖ < separation / 2 at hcut
    have hnorm := congrArg norm (childGauge_realOffset (scaleAt p) (scaleAt_pos hp) hz.1.1
      (contour_ne_one hz.1))
    simp only [norm_mul, norm_real, Real.norm_eq_abs] at hnorm
    rw [← hnorm, ← hi, norm_realOffset_realCayley, abs_of_pos (sub_pos.mpr a_lt_b)] at hcut
    change separation < separation / 2 at hcut
    linarith [separation_pos]

theorem oneNodeSewingPatch_mapsTo {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    {p : SewingParameters 1 0} (hp : SewingPositive p) :
    MapsTo ((oneNodeSewingPatch X Y v).embed p)
      {z | (p, z) ∈ (oneNodeSewingPatch X Y v).region} (oneNodeParentDomain p).surface := by
  fin_cases v
  · exact rootRegion_mapsTo p hp
  · intro z hz
    change (oneNodeSewingPatch X Y 1).embed p z ∈ (oneNodeParentDomain p).surface
    rw [oneNodeSewingPatch_eq_gauge X Y 1 hp hz, oneNodeSewingGauge, dite_eq_left hp]
    exact childRegion_mapsTo p hp hz

theorem oneNodeSewingPatch_injOn {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    {p : SewingParameters 1 0} (hp : SewingPositive p) :
    InjOn ((oneNodeSewingPatch X Y v).embed p) {z | (p, z) ∈ (oneNodeSewingPatch X Y v).region} := by
  intro z hz w hw heq
  rw [oneNodeSewingPatch_eq_gauge X Y v hp hz, oneNodeSewingPatch_eq_gauge X Y v hp hw] at heq
  exact (oneNodeSewingGauge v p).inverse.1.injOn
    (oneNodeSewingPatch_region_surface X Y v hz).1 (oneNodeSewingPatch_region_surface X Y v hw).1 heq

private abbrev SurfacePoint := {w : TotalPoint // w.2 ∈ normalizedTriangle.surface}

private theorem continuous_surface_inverseCayley :
    Continuous (fun w : SurfacePoint ↦ inverseCayley w.val.2) := by
  refine continuous_iff_continuousAt.mpr fun w ↦ ?_
  have hproj : Continuous (fun w : SurfacePoint ↦ w.val.2) :=
    continuous_snd.comp continuous_subtype_val
  exact ContinuousAt.comp' (f := fun q : SurfacePoint ↦ q.val.2) (g := inverseCayley)
    (inverseCayley_continuousAt (contour_ne_one w.property)) hproj.continuousAt

/-- Both component regions are open relative to the product of parameter space
and the entire punctured triangle, including at the zero parameter. -/
theorem oneNodeSewingPatch_isOpen_region {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    IsOpen {w : {w : SewingParameters 1 0 × ℂ // w.2 ∈ ((oneNodeSewingPatch X Y v).componentDomain w.1).surface} |
      w.val ∈ (oneNodeSewingPatch X Y v).region} := by
  have hs : Continuous (fun w : SurfacePoint ↦ scaleAt w.val.1) :=
    contDiff_scaleAt.continuous.comp (continuous_fst.comp continuous_subtype_val)
  have hu : Continuous (fun w : SurfacePoint ↦ realOffset w.val.2) :=
    continuous_surface_inverseCayley.sub continuous_const
  fin_cases v
  · have heq : {w : SurfacePoint | w.val ∈ rootRegion} =
        {w : SurfacePoint | 2 * separation * |scaleAt w.val.1| < ‖realOffset w.val.2‖} := by
      ext w
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨w.property, h⟩⟩
    change IsOpen {w : SurfacePoint | w.val ∈ rootRegion}
    rw [heq]
    exact isOpen_lt (continuous_const.mul hs.abs) hu.norm
  · have heq : {w : SurfacePoint | w.val ∈ childRegion} =
        {w : SurfacePoint | |scaleAt w.val.1| * ‖realOffset w.val.2‖ < separation / 2} ∩
          {w : SurfacePoint | childDenominator w.val ≠ 0} := by
      ext w
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨w.property, h⟩⟩
    change IsOpen {w : SurfacePoint | w.val ∈ childRegion}
    rw [heq]
    have hden : Continuous (fun w : SurfacePoint ↦ childDenominator w.val) :=
      (continuous_const.add ((Complex.continuous_ofReal.comp hs).mul hu)).add continuous_const
    exact (isOpen_lt (hs.abs.mul hu.norm) continuous_const).inter
      (isOpen_ne_fun hden continuous_const)

private theorem contDiffAt_inverseCayley {z : ℂ} (hz : z ≠ 1) :
    ContDiffAt ℝ ∞ inverseCayley z := by
  unfold inverseCayley
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hn : AnalyticAt ℂ (fun w : ℂ ↦ I * (1 + w)) z := by fun_prop
  have hd : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) z := by fun_prop
  exact ((hn.div hd hden).restrictScalars (𝕜 := ℝ)).contDiffAt

private theorem contDiffAt_cayley {z : ℂ} (hden : z + I ≠ 0) : ContDiffAt ℝ ∞ cayley z := by
  unfold cayley
  have hn : AnalyticAt ℂ (fun w : ℂ ↦ w - I) z := by fun_prop
  have hd : AnalyticAt ℂ (fun w : ℂ ↦ w + I) z := by fun_prop
  exact ((hn.div hd hden).restrictScalars (𝕜 := ℝ)).contDiffAt

/-- The actual embeddings are jointly smooth in the parameter and the source
coordinate on the respective cut regions. -/
theorem oneNodeSewingPatch_contDiffOn {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    ContDiffOn ℝ ∞ (fun w : SewingParameters 1 0 × ℂ ↦ (oneNodeSewingPatch X Y v).embed w.1 w.2)
      (oneNodeSewingPatch X Y v).region := by
  fin_cases v
  · exact contDiff_snd.contDiffOn
  · change ContDiffOn ℝ ∞ (fun w : TotalPoint ↦ forwardFormula (scaleAt w.1, w.2)) childRegion
    intro w hw
    have hU : ContDiffAt ℝ ∞ (fun q : TotalPoint ↦ realOffset q.2) w := by
      have hW := (contDiffAt_inverseCayley (contour_ne_one hw.1)).comp w contDiff_snd.contDiffAt
      exact hW.sub contDiffAt_const
    have hs : ContDiffAt ℝ ∞ (fun q : TotalPoint ↦ (scaleAt q.1 : ℂ)) w := by
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp w
        ((contDiff_scaleAt.comp contDiff_fst).contDiffAt)
    have hA : ContDiffAt ℝ ∞ (fun q : TotalPoint ↦ (a : ℂ) + (scaleAt q.1 : ℂ) * realOffset q.2) w :=
      contDiffAt_const.add (hs.mul hU)
    exact ((contDiffAt_cayley hw.2.2).comp w hA).contDiffWithinAt

theorem oneNodeSewingPatch_contDiffOn_embed {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    (p : SewingParameters 1 0) :
    ContDiffOn ℝ ∞ ((oneNodeSewingPatch X Y v).embed p)
      {z | (p, z) ∈ (oneNodeSewingPatch X Y v).region} := by
  have hmap : ContDiff ℝ ∞ (fun z : ℂ ↦ (p, z)) := contDiff_const.prodMk contDiff_id
  exact (oneNodeSewingPatch_contDiffOn X Y v).comp hmap.contDiffOn fun z hz ↦ hz

/-- The geometry clauses of `PlumbingRealization` for this particular patch. -/
theorem oneNodeSewingPatch_geometry {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    let C := oneNodeSewingPatch X Y v
    (∀ p, SewingPositive p →
      ContDiffOn ℝ ∞ (C.embed p) {z | (p, z) ∈ C.region} ∧
      InjOn (C.embed p) {z | (p, z) ∈ C.region} ∧
      {z | (p, z) ∈ C.region} ⊆ (C.componentDomain p).surface ∧
      MapsTo (C.embed p) {z | (p, z) ∈ C.region} (C.parentDomain p).surface) ∧
    C.thin ⊆ C.region ∧
    (∀ p, SewingNodal p → ∀ z ∈ (C.componentDomain p).surface, (p, z) ∈ C.region) ∧
    IsOpen {w : {w : SewingParameters 1 0 × ℂ // w.2 ∈ (C.componentDomain w.1).surface} | w.val ∈ C.region} ∧
    ContDiffOn ℝ ∞ (fun w : SewingParameters 1 0 × ℂ ↦ C.embed w.1 w.2) C.region ∧
    (∀ i, ContDiff ℝ ∞ (fun p ↦ (C.componentDomain p).angle i)) ∧
    ∀ p, SewingPositive p → ∃ φ : DiscAutomorphism, EqOn (C.embed p) φ.toFun {z | (p, z) ∈ C.region} := by
  dsimp only
  exact ⟨fun p hp ↦ ⟨oneNodeSewingPatch_contDiffOn_embed X Y v p,
    oneNodeSewingPatch_injOn X Y v hp, oneNodeSewingPatch_region_surface X Y v,
    oneNodeSewingPatch_mapsTo X Y v hp⟩, oneNodeSewingPatch_thin_subset_region X Y v,
    fun _ hp ↦ oneNodeSewingPatch_nodal_region X Y v hp, oneNodeSewingPatch_isOpen_region X Y v,
    oneNodeSewingPatch_contDiffOn X Y v, fun _ ↦ contDiff_const,
    fun p hp ↦ ⟨oneNodeSewingGauge v p, oneNodeSewingPatch_eq_gauge X Y v hp⟩⟩

private theorem continuous_oneNodeParameter : Continuous oneNodeParameter :=
  (continuous_pi fun _ ↦ continuous_id).prodMk continuous_const

private def parameterHomeomorph : SewingParameters 1 0 ≃ₜ ℝ where
  toFun := parameter
  invFun := oneNodeParameter
  left_inv := oneNodeParameter_parameter
  right_inv := parameter_oneNodeParameter
  continuous_toFun := continuous_parameter
  continuous_invFun := continuous_oneNodeParameter

private theorem parameter_mem_closure {p : SewingParameters 1 0} (hp : ∀ i, 0 ≤ p.1 i) :
    p ∈ closure {p : SewingParameters 1 0 | SewingPositive p} := by
  have heq : {p : SewingParameters 1 0 | SewingPositive p} = parameterHomeomorph ⁻¹' Ioi 0 := by
    ext p
    exact sewingPositive_iff_parameter p
  rw [heq, ← parameterHomeomorph.preimage_closure, closure_Ioi]
  exact hp 0

private def normalizedOneNodeDomain (p : SewingParameters 1 0) : NormalizedDomain 3 :=
  ⟨oneNodeParentDomain p, oneNodeParentDomain_normalized p⟩

private def chartTarget : Set (NormalizedDomain 3) :=
  {d | d.val.angle 2 < boundaryCayleyAngle (movingMark (1 / 4))}

private theorem movingMark_strictMono : StrictMono movingMark := by
  intro x y hxy
  unfold movingMark
  linarith [mul_lt_mul_of_pos_right hxy separation_pos]

private theorem normalizedOneNodeDomain_mem {p : SewingParameters 1 0} (hp : SewingPositive p) :
    normalizedOneNodeDomain p ∈ chartTarget := by
  change (oneNodeParentDomain p).angle 2 < boundaryCayleyAngle (movingMark (1 / 4))
  rw [oneNodeParentDomain_pos p hp]
  exact strictMono_boundaryCayleyAngle (movingMark_strictMono (scaleAt_lt p))

private theorem normalized_angle_two_mem (d : NormalizedDomain 3) :
    d.val.angle 2 ∈ Ioo 0 (2 * Real.pi) := by
  refine ⟨?_, d.val.angle_lt 2⟩
  rw [← d.property.1]
  exact d.val.ordered (by decide : (0 : Fin 4) < 2)

private def recoverScale (d : NormalizedDomain 3) : ℝ := (boundaryCayleyCoordinate (d.val.angle 2) - a) / separation

private theorem recoverScale_pos (d : NormalizedDomain 3) : 0 < recoverScale d := by
  have hα : α < d.val.angle 2 := by
    change 2 * Real.pi / 3 < d.val.angle 2
    rw [← d.property.2.2 (1 : Fin 4) rfl]
    exact d.val.ordered (by decide : (1 : Fin 4) < 2)
  exact div_pos (sub_pos.mpr (strictMonoOn_boundaryCayleyCoordinate α_mem (normalized_angle_two_mem d) hα))
    separation_pos

private theorem recoverScale_lt {d : NormalizedDomain 3} (hd : d ∈ chartTarget) :
    recoverScale d < 1 / 4 := by
  have hc := strictMonoOn_boundaryCayleyCoordinate (normalized_angle_two_mem d)
    (boundaryCayleyAngle_mem (movingMark (1 / 4))) hd
  rw [boundaryCayleyCoordinate_angle] at hc
  unfold recoverScale
  apply (div_lt_iff₀ separation_pos).mpr
  unfold movingMark at hc
  linarith

private def recoverParameter (d : NormalizedDomain 3) : ℝ := -Real.log (1 - 4 * recoverScale d)

private theorem recoverParameter_pos {d : NormalizedDomain 3} (hd : d ∈ chartTarget) :
    0 < recoverParameter d := by
  unfold recoverParameter
  exact neg_pos.mpr (Real.log_neg (by linarith [recoverScale_lt hd]) (by linarith [recoverScale_pos d]))

private theorem recoverScale_normalizedOneNodeDomain {p : SewingParameters 1 0} (hp : SewingPositive p) :
    recoverScale (normalizedOneNodeDomain p) = scaleAt p := by
  change (boundaryCayleyCoordinate ((oneNodeParentDomain p).angle 2) - a) / separation = _
  rw [oneNodeParentDomain_pos p hp]
  change (boundaryCayleyCoordinate (boundaryCayleyAngle (movingMark (scaleAt p))) - a) / separation = _
  rw [boundaryCayleyCoordinate_angle, movingMark, add_sub_cancel_left, mul_div_cancel_right₀ _ separation_pos.ne']

private theorem recoverParameter_left_inv {p : SewingParameters 1 0} (hp : SewingPositive p) :
    recoverParameter (normalizedOneNodeDomain p) = parameter p := by
  rw [recoverParameter, recoverScale_normalizedOneNodeDomain hp]
  have heq : 1 - 4 * scaleAt p = Real.exp (-(parameter p)) := by
    unfold scaleAt oneNodeScale
    ring
  rw [heq, Real.log_exp, neg_neg]

private theorem recoverParameter_right_inv {d : NormalizedDomain 3} (hd : d ∈ chartTarget) :
    normalizedOneNodeDomain (oneNodeParameter (recoverParameter d)) = d := by
  have hp : SewingPositive (oneNodeParameter (recoverParameter d)) :=
    (sewingPositive_iff_parameter _).mpr (recoverParameter_pos hd)
  have heq : scaleAt (oneNodeParameter (recoverParameter d)) = recoverScale d := by
    rw [scaleAt, parameter_oneNodeParameter, oneNodeScale, recoverParameter, neg_neg,
      Real.exp_log (by linarith [recoverScale_lt hd])]
    ring
  have hc : movingMark (recoverScale d) = boundaryCayleyCoordinate (d.val.angle 2) := by
    unfold movingMark recoverScale
    rw [div_mul_cancel₀ _ separation_pos.ne']
    ring
  apply Subtype.ext
  change oneNodeParentDomain (oneNodeParameter (recoverParameter d)) = d.val
  rw [oneNodeParentDomain_pos _ hp]
  have hAngle : (gluedQuadrilateral _ (scaleAt_pos hp) (scaleAt_lt_one _)).angle = d.val.angle := by
    funext i
    fin_cases i
    · exact d.property.1.symm
    · exact (d.property.2.2 1 rfl).symm
    · change boundaryCayleyAngle (movingMark (scaleAt (oneNodeParameter (recoverParameter d)))) = d.val.angle 2
      rw [heq, hc, boundaryCayleyAngle_coordinate (normalized_angle_two_mem d)]
    · exact d.property.2.1.symm
  generalize gluedQuadrilateral _ (scaleAt_pos hp) (scaleAt_lt_one _) = d' at hAngle ⊢
  rcases d with ⟨⟨u, _, _, _⟩, _⟩
  rcases d' with ⟨v, _, _, _⟩
  change v = u at hAngle
  cases hAngle
  rfl

private theorem continuous_normalized_angles : Continuous (fun d : NormalizedDomain 3 ↦ d.val.angle) :=
  (show Continuous (fun d : Domain 3 ↦ d.angle) from continuous_induced_dom).comp continuous_subtype_val

private theorem continuous_normalized_angle_two : Continuous (fun d : NormalizedDomain 3 ↦ d.val.angle 2) :=
  (continuous_apply 2).comp continuous_normalized_angles

private theorem continuous_boundaryCayleyAngle : Continuous boundaryCayleyAngle := by
  unfold boundaryCayleyAngle
  exact (Real.continuous_arctan.add continuous_const).const_mul 2

private theorem continuousOn_normalizedOneNodeDomain :
    ContinuousOn normalizedOneNodeDomain {p | SewingPositive p} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Continuous.subtype_mk
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  have heq : (fun p : {p : SewingParameters 1 0 // SewingPositive p} ↦ (oneNodeParentDomain p.val).angle i) =
      (fun p : {p : SewingParameters 1 0 // SewingPositive p} ↦
        ![0, α, boundaryCayleyAngle (movingMark (scaleAt p.val)), β] i) := by
    funext p
    rw [oneNodeParentDomain_pos p.val p.property]
    rfl
  change Continuous (fun p : {p : SewingParameters 1 0 // SewingPositive p} ↦ (oneNodeParentDomain p.val).angle i)
  rw [heq]
  have hscale : Continuous (fun p : {p : SewingParameters 1 0 // SewingPositive p} ↦ scaleAt p.val) :=
    contDiff_scaleAt.continuous.comp continuous_subtype_val
  have hmark : Continuous movingMark := continuous_const.add (continuous_id.mul continuous_const)
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_boundaryCayleyAngle.comp (hmark.comp hscale)
  · exact continuous_const

private theorem continuous_recoverScale : Continuous recoverScale := by
  have hcoord : Continuous (fun d : NormalizedDomain 3 ↦ boundaryCayleyCoordinate (d.val.angle 2)) := by
    refine continuous_iff_continuousAt.mpr fun d ↦ ?_
    have hc : ContinuousAt boundaryCayleyCoordinate (d.val.angle 2) := by
      unfold boundaryCayleyCoordinate
      have hne : Real.sin (d.val.angle 2 / 2) ≠ 0 := (sin_half_pos (normalized_angle_two_mem d)).ne'
      fun_prop
    exact ContinuousAt.comp' (f := fun q : NormalizedDomain 3 ↦ q.val.angle 2)
      (g := boundaryCayleyCoordinate) hc continuous_normalized_angle_two.continuousAt
  exact (hcoord.sub continuous_const).div_const separation

private theorem continuousOn_recoverParameter : ContinuousOn recoverParameter chartTarget := by
  have h : Continuous (fun d : NormalizedDomain 3 ↦ 1 - 4 * recoverScale d) :=
    continuous_const.sub (continuous_const.mul continuous_recoverScale)
  exact (h.continuousOn.log (fun d hd ↦ (show 0 < 1 - 4 * recoverScale d by
    linarith [recoverScale_lt hd]).ne')).neg

/-- The positive gluing coordinate gives an open chart of the normalized
four-pointed discs near the chosen nodal degeneration. -/
def oneNodeSewingChart : OpenPartialHomeomorph (SewingParameters 1 0) (NormalizedDomain 3) where
  toFun := normalizedOneNodeDomain
  invFun d := oneNodeParameter (recoverParameter d)
  source := {p | SewingPositive p}
  target := chartTarget
  map_source' _ := normalizedOneNodeDomain_mem
  map_target' d hd := (sewingPositive_iff_parameter _).mpr (recoverParameter_pos hd)
  left_inv' p hp := by rw [recoverParameter_left_inv hp, oneNodeParameter_parameter]
  right_inv' _ := recoverParameter_right_inv
  open_source := by
    have heq : {p : SewingParameters 1 0 | SewingPositive p} = parameter ⁻¹' Ioi 0 := by
      ext p
      exact sewingPositive_iff_parameter p
    rw [heq]
    exact isOpen_Ioi.preimage continuous_parameter
  open_target := isOpen_lt continuous_normalized_angle_two continuous_const
  continuousOn_toFun := continuousOn_normalizedOneNodeDomain
  continuousOn_invFun := continuous_oneNodeParameter.comp_continuousOn continuousOn_recoverParameter

/-- This pair of patches satisfies the chart clause with one genuine gluing
coordinate and no component moduli. -/
theorem oneNodeSewingPatch_coordinates {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    (1 : ℕ) + 0 = 3 - 2 ∧
      ∃ e : OpenPartialHomeomorph (SewingParameters 1 0) (NormalizedDomain 3),
        e.source = {p | SewingPositive p} ∧
        (∀ p ∈ e.source, SewingPositive p ∧ (oneNodeSewingPatch X Y v).parentDomain p = (e p).val) ∧
        ∀ p z, (p, z) ∈ (oneNodeSewingPatch X Y v).region →
          (∀ i, 0 ≤ p.1 i) → p ∈ closure e.source := by
  exact ⟨rfl, oneNodeSewingChart, rfl, fun _ hp ↦ ⟨hp, rfl⟩, fun _ _ _ hp ↦ parameter_mem_closure hp⟩

private def rootParentFlag : Fin 3 → Fin 4 := ![0, 1, 3]

private def childParentFlag : Fin 3 → Fin 4 := ![0, 1, 2]

private theorem root_puncture_into_parent (p : SewingParameters 1 0) (hp : SewingPositive p) (i : Fin 3) :
    normalizedTriangle.puncture i = (oneNodeParentDomain p).puncture (rootParentFlag i) := by
  rw [oneNodeParentDomain_pos p hp]
  fin_cases i
  · change normalizedTriangle.puncture 0 = (gluedQuadrilateral _ _ _).puncture 0
    rw [gluedQuadrilateral, triangle_puncture_0, quadrilateral_puncture_0]
  · change normalizedTriangle.puncture 1 = (gluedQuadrilateral _ _ _).puncture 1
    rw [gluedQuadrilateral, triangle_puncture_1, quadrilateral_puncture_1]
  · change normalizedTriangle.puncture 2 = (gluedQuadrilateral _ _ _).puncture 3
    rw [gluedQuadrilateral, triangle_puncture_2, quadrilateral_puncture_3]

private theorem child_puncture_into_parent (p : SewingParameters 1 0) (hp : SewingPositive p) (i : Fin 3) :
    (oneNodeChildGauge (scaleAt p) (scaleAt_pos hp)).toFun (normalizedTriangle.puncture i) =
      (oneNodeParentDomain p).puncture (childParentFlag i) := by
  rw [oneNodeParentDomain_pos p hp]
  fin_cases i
  · change (oneNodeChildGauge _ _).toFun (normalizedTriangle.puncture 0) =
      (gluedQuadrilateral _ _ _).puncture 0
    rw [gluedQuadrilateral, triangle_puncture_0, quadrilateral_puncture_0, childGauge_one]
  · change (oneNodeChildGauge _ _).toFun (normalizedTriangle.puncture 1) =
      (gluedQuadrilateral _ _ _).puncture 1
    rw [gluedQuadrilateral, triangle_puncture_1, quadrilateral_puncture_1,
      childGauge_realCayley, sub_self, mul_zero, add_zero]
  · change (oneNodeChildGauge _ _).toFun (normalizedTriangle.puncture 2) =
      (gluedQuadrilateral _ _ _).puncture 2
    rw [gluedQuadrilateral, triangle_puncture_2, quadrilateral_puncture_2, childGauge_realCayley]
    rfl

/-- The holomorphic root coordinate at the first input, with its zero at the
internal flag. -/
def oneNodeRootCoordinate (z : ℂ) : ℂ := realOffset z

/-- The holomorphic child coordinate at the output, with its zero at infinity. -/
def oneNodeChildCoordinate (z : ℂ) : ℂ := -1 / realOffset z

/-- In the two actual node coordinates the transition is the real plumbing
relation `u * v = -s`. Both cut charts use this same change of coordinates. -/
theorem oneNodeChildGauge_plumbing_relation (s : ℝ) (hs : 0 < s) {z : ℂ}
    (hz : z ∈ normalizedTriangle.surface) :
    oneNodeRootCoordinate ((oneNodeChildGauge s hs).toFun z) * oneNodeChildCoordinate z = -(s : ℂ) := by
  unfold oneNodeRootCoordinate oneNodeChildCoordinate
  rw [childGauge_realOffset s hs hz.1 (contour_ne_one hz)]
  have hn : realOffset z ≠ 0 := sub_ne_zero.mpr (inverseCayley_ne_a hz)
  field_simp [hn]

/-- The image in the common parent of one component's cut chart. -/
def oneNodeSewingPatchImage {O : Type} (X Y : Fin 3 → O) (v : Fin 2) (p : SewingParameters 1 0) : Set ℂ :=
  (oneNodeSewingPatch X Y v).embed p '' {z | (p, z) ∈ (oneNodeSewingPatch X Y v).region}

private theorem rootImage_iff {O : Type} (X Y : Fin 3 → O) {p : SewingParameters 1 0}
    (hp : SewingPositive p) {z : ℂ} :
    z ∈ oneNodeSewingPatchImage X Y 0 p ↔
      z ∈ (oneNodeParentDomain p).surface ∧ 2 * separation * scaleAt p < ‖realOffset z‖ := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨oneNodeSewingPatch_mapsTo X Y 0 hp hw, ?_⟩
    change 2 * separation * scaleAt p < ‖realOffset w‖
    have hm : (p, w) ∈ rootRegion := hw
    simpa only [abs_of_pos (scaleAt_pos hp)] using hm.2
  · rintro ⟨hz, hcut⟩
    have hzroot : z ∈ normalizedTriangle.surface := by
      refine ⟨hz.1, ?_⟩
      rintro ⟨i, hi⟩
      exact hz.2 ⟨rootParentFlag i, (root_puncture_into_parent p hp i).symm.trans hi⟩
    have hm : (p, z) ∈ rootRegion := ⟨hzroot, by rwa [abs_of_pos (scaleAt_pos hp)]⟩
    exact ⟨z, hm, rfl⟩

private theorem childImage_iff {O : Type} (X Y : Fin 3 → O) {p : SewingParameters 1 0}
    (hp : SewingPositive p) {z : ℂ} :
    z ∈ oneNodeSewingPatchImage X Y 1 p ↔
      z ∈ (oneNodeParentDomain p).surface ∧ ‖realOffset z‖ < separation / 2 := by
  let f := oneNodeChildGauge (scaleAt p) (scaleAt_pos hp)
  have hemb {w : ℂ} (hw : (p, w) ∈ (oneNodeSewingPatch X Y 1).region) :
      (oneNodeSewingPatch X Y 1).embed p w = f.toFun w := by
    have h := oneNodeSewingPatch_eq_gauge X Y 1 hp hw
    rwa [oneNodeSewingGauge, dite_eq_left hp] at h
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨oneNodeSewingPatch_mapsTo X Y 1 hp hw, ?_⟩
    have hm : (p, w) ∈ childRegion := hw
    rw [hemb hw, childGauge_realOffset _ _ hm.1.1 (contour_ne_one hm.1), norm_mul, norm_real, Real.norm_eq_abs]
    exact hm.2.1
  · rintro ⟨hz, hcut⟩
    let w := f.invFun z
    have hw_closed : w ∈ closedDisc := f.mapsTo_closed_inv hz.1
    have hw_eq : f.toFun w = z := f.inverse.2 hz.1
    have hw_tri : w ∈ normalizedTriangle.surface := by
      refine ⟨hw_closed, ?_⟩
      rintro ⟨i, hi⟩
      apply hz.2
      exact ⟨childParentFlag i, (child_puncture_into_parent p hp i).symm.trans
        ((congrArg f.toFun hi).trans hw_eq)⟩
    have hWhalf := inverseCayley_im_nonneg hw_closed (contour_ne_one hw_tri)
    have hden : childDenominator (p, w) ≠ 0 :=
      add_I_ne_zero_of_im_nonneg (affine_im_nonneg a (scaleAt_pos hp).le hWhalf)
    have hw_cut : |scaleAt p| * ‖realOffset w‖ < separation / 2 := by
      rw [← Real.norm_eq_abs, ← norm_real, ← norm_mul,
        ← childGauge_realOffset _ (scaleAt_pos hp) hw_closed (contour_ne_one hw_tri), hw_eq]
      exact hcut
    have hw_region : (p, w) ∈ childRegion := ⟨hw_tri, hw_cut, hden⟩
    exact ⟨w, hw_region, (hemb hw_region).trans hw_eq⟩

/-- The two actual component images cover the entire smoothed punctured disc. -/
theorem oneNodeSewingPatch_covers {O : Type} (X Y : Fin 3 → O) {p : SewingParameters 1 0}
    (hp : SewingPositive p) :
    oneNodeSewingPatchImage X Y 0 p ∪ oneNodeSewingPatchImage X Y 1 p = (oneNodeParentDomain p).surface := by
  have hsep : 2 * separation * scaleAt p < separation / 2 := by
    have h := mul_lt_mul_of_pos_right (scaleAt_lt p) separation_pos
    linarith
  ext z
  change z ∈ oneNodeSewingPatchImage X Y 0 p ∨ z ∈ oneNodeSewingPatchImage X Y 1 p ↔ _
  rw [rootImage_iff X Y hp, childImage_iff X Y hp]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hz
    rcases lt_or_ge (2 * separation * scaleAt p) ‖realOffset z‖ with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h.trans_lt hsep⟩

/-- The common image is the open radial overlap of the half-plane neck cuts.
Its bounding radii are in ratio `1 / (4*s)`. -/
def oneNodeNeckOverlap (p : SewingParameters 1 0) : Set ℂ :=
  {z | z ∈ (oneNodeParentDomain p).surface ∧
    2 * separation * scaleAt p < ‖realOffset z‖ ∧ ‖realOffset z‖ < separation / 2}

theorem oneNodeSewingPatch_overlap {O : Type} (X Y : Fin 3 → O) {p : SewingParameters 1 0}
    (hp : SewingPositive p) :
    oneNodeSewingPatchImage X Y 0 p ∩ oneNodeSewingPatchImage X Y 1 p = oneNodeNeckOverlap p := by
  ext z
  change (z ∈ oneNodeSewingPatchImage X Y 0 p ∧ z ∈ oneNodeSewingPatchImage X Y 1 p) ↔
    z ∈ (oneNodeParentDomain p).surface ∧ 2 * separation * scaleAt p < ‖realOffset z‖ ∧
      ‖realOffset z‖ < separation / 2
  rw [rootImage_iff X Y hp, childImage_iff X Y hp]
  exact ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩

end JainFirst.NativeInterface.V2
