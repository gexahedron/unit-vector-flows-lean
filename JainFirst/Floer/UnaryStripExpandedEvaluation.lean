module

public import JainFirst.Floer.UnaryStripExpandedFormula
import all JainFirst.Floer.UnaryStripExpandedFormula
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.UnaryStripTransport
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
import all JainFirst.Floer.V4.PairExistence.StationaryStripCompactification

/-! The joint compactified formula agrees on the finite strip with the
actual explicit polygon expansion and full marked chart. -/

public noncomputable section

open Complex Function Set
open scoped BigOperators ContDiff Topology

namespace JainFirst.Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open DiscBoundaryExpansion
open Native.Slice.Block (denseRange_stripParameter)

local notation "Square" => ChordInterval × ChordInterval
local notation "Parameters" => ℝ × Square

private theorem stripExp_factor (s : ℝ) (t : ChordInterval) :
    stripExp s t = (Real.exp (-Real.pi * s) : ℂ) * endRay t := by
  simp only [stripExp, endRay, stripPoint, ofReal_zero, zero_add, ofReal_exp, ofReal_mul, ofReal_neg]
  rw [show -(Real.pi : ℂ) * ((s : ℂ) + (t : ℝ) * I) =
    -(Real.pi : ℂ) * s + -(Real.pi : ℂ) * ((t : ℝ) * I) by ring,
    Complex.exp_add, mul_neg]

private theorem punc_fin_one (d : PolygonDomain 1) :
    d.puncture 1 = d.puncture 0 * toDisc (realInput d : ℂ) := by
  have h := normalizeUnaryDomain_puncture d 1
  change d.puncture 0 * (translateDisc (realInput d)).toFun (canonicalDomain.puncture 1) =
    d.puncture 1 at h
  rw [puncture_one, translateDisc_neg_one] at h
  exact h.symm

private theorem unaryFullStripChart_cayley (d : PolygonDomain 1) (s : ℝ) (t : ChordInterval) :
    unaryFullStripChart d (s, t) =
      d.puncture 0 * toDisc (stripExp s t + (realInput d : ℂ)) := by
  change d.puncture 0 * (translateDisc (realInput d)).toFun
    ((stripExp s t - I) / (stripExp s t + I)) = _
  rw [translateDisc_cayley _ (stripExp_im_nonneg t.property)]
  rfl

private theorem cayley_input_sub_ne_zero (r : ℝ) : (r : ℂ) - I ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp [Complex.sub_im] at he

private theorem cayley_input_add_ne_zero (r : ℝ) : (r : ℂ) + I ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp [Complex.add_im] at he

private theorem firstArgument_scaled (q : Parameters) :
    1 - rawCayleyPoint q = ((q.2.1 : ℝ) : ℂ) * firstArgument q := by
  unfold rawCayleyPoint firstArgument
  field_simp [firstDenominator_ne_zero q]
  unfold firstDenominator
  ring

private theorem secondDenominator_mul_ray (q : Parameters) :
    secondDenominator q * endRay q.2.2 = firstDenominator q * ((q.1 : ℂ) - I) := by
  have hc : star (endRay q.2.2) * endRay q.2.2 = 1 :=
    (mul_comm _ _).trans (endRay_mul_conj q.2.2)
  have hI : ((q.1 : ℂ) + I) * ((q.1 : ℂ) - I) = (q.1 : ℂ)^2 + 1 := by
    calc
      _ = (q.1 : ℂ)^2 - Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq, sub_neg_eq_add]
  change ((_ - _) * (_ - I) + _ * _ * _) * endRay q.2.2 = _
  rw [add_mul, mul_assoc (_ * _) (star (endRay q.2.2)), hc, mul_one, ← hI]
  unfold firstDenominator
  ring

private theorem secondArgument_scaled (q : Parameters) :
    1 - rawCayleyPoint q / toDisc (q.1 : ℂ) =
      ((1 - (q.2.1 : ℝ) : ℝ) : ℂ) * secondArgument q := by
  let n : ℂ := (1 - ((q.2.1 : ℝ) : ℂ)) * endRay q.2.2 +
    ((q.2.1 : ℝ) : ℂ) * ((q.1 : ℂ) - I)
  let a : ℂ := endRay q.2.2
  let c : ℂ := (q.1 : ℂ)
  let l : ℂ := ((q.2.1 : ℝ) : ℂ)
  have hDen : firstDenominator q ≠ 0 := firstDenominator_ne_zero q
  have hDen' : secondDenominator q ≠ 0 := secondDenominator_ne_zero q
  have hc₀ : c - I ≠ 0 := cayley_input_sub_ne_zero q.1
  have hc₁ : c + I ≠ 0 := cayley_input_add_ne_zero q.1
  change 1 - (n / firstDenominator q) / ((c - I) / (c + I)) =
    _ * ((-2 * I) / secondDenominator q)
  rw [Complex.ofReal_sub, Complex.ofReal_one]
  have hN : firstDenominator q * (c - I) - n * (c + I) =
      (1 - l) * (-2 * I) * a := by
    change ((1 - l) * a + l * (c + I)) * (c - I) -
      ((1 - l) * a + l * (c - I)) * (c + I) = _
    ring
  calc
    _ = (firstDenominator q * (c - I) - n * (c + I)) /
        (firstDenominator q * (c - I)) := by
      field_simp [hDen, hc₀]
    _ = (1 - l) * ((-2 * I) / secondDenominator q) := by
      rw [hN, ← secondDenominator_mul_ray]
      field_simp [hDen', endRay_ne_zero q.2.2]
      rfl

private theorem rawCayleyPoint_finite (d : PolygonDomain 1) (s : ℝ) (t : ChordInterval) :
    rawCayleyPoint (compactFeatures (d, (stripParameter s, t))) =
      toDisc (stripExp s t + (realInput d : ℂ)) := by
  let q := compactFeatures (d, (stripParameter s, t))
  let l : ℂ := ((q.2.1 : ℝ) : ℂ)
  let r : ℂ := (realInput d : ℂ)
  let ρ : ℝ := Real.exp (-Real.pi * s)
  have hl : (q.2.1 : ℝ) = (1 + ρ)⁻¹ := unaryCompactLength_stripParameter s
  have hρ : 0 < ρ := Real.exp_pos _
  have hBalance : 1 - (q.2.1 : ℝ) = (q.2.1 : ℝ) * ρ := by
    rw [hl]
    field_simp [ne_of_gt (add_pos zero_lt_one hρ)]
    ring
  have hLC : 1 - l = l * (ρ : ℂ) := by
    change (1 : ℂ) - ((q.2.1 : ℝ) : ℂ) = ((q.2.1 : ℝ) : ℂ) * (ρ : ℂ)
    exact_mod_cast hBalance
  have hl₀ : l ≠ 0 := Complex.ofReal_ne_zero.mpr (hl ▸ inv_ne_zero (by positivity))
  change ((1 - l) * endRay t + l * (r - I)) /
      ((1 - l) * endRay t + l * (r + I)) = toDisc (stripExp s t + r)
  rw [hLC, stripExp_factor]
  unfold toDisc
  have hNum : l * (ρ : ℂ) * endRay t + l * (r - I) =
      l * ((ρ : ℂ) * endRay t + r - I) := by ring
  have hDen : l * (ρ : ℂ) * endRay t + l * (r + I) =
      l * ((ρ : ℂ) * endRay t + r + I) := by ring
  rw [hNum, hDen, mul_div_mul_left _ _ hl₀]

/-- On each finite closed strip point, the jointly continuous extension reads
the original expanded source, with its original two moving marks. -/
theorem expandedUnaryStripValue_eq (d : PolygonDomain 1) (s : ℝ) (t : ChordInterval) :
    expandedUnaryStripValue (d, (stripParameter s, t)) =
      expandPoint d (unaryFullStripChart d (s, t)) := by
  let q := compactFeatures (d, (stripParameter s, t))
  let z := unaryFullStripChart d (s, t)
  have hz : z = d.puncture 0 * rawCayleyPoint q :=
    (unaryFullStripChart_cayley d s t).trans (congrArg _ (rawCayleyPoint_finite d s t).symm)
  have hP : d.puncture 0 ≠ 0 := Complex.exp_ne_zero _
  have hArg₀ : (1 - z / d.puncture 0).arg = (firstArgument q).arg := by
    rw [hz, mul_comm (d.puncture 0), mul_div_cancel_right₀ _ hP, firstArgument_scaled]
    apply Complex.arg_real_mul
    change 0 < (unaryCompactLength (stripParameter s) : ℝ)
    rw [unaryCompactLength_stripParameter]
    positivity
  have hArg₁ : (1 - z / d.puncture 1).arg = (secondArgument q).arg := by
    rw [hz, punc_fin_one d, mul_div_mul_left _ _ hP]
    change (1 - rawCayleyPoint q / toDisc (q.1 : ℂ)).arg = _
    rw [secondArgument_scaled]
    apply Complex.arg_real_mul
    change 0 < 1 - (unaryCompactLength (stripParameter s) : ℝ)
    rw [unaryCompactLength_stripParameter]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-Real.pi * s)]))
  change expandedUnaryStripValue (d, (stripParameter s, t)) = expandPoint d z
  rw [expandPoint, Fin.sum_univ_two, hArg₀, hArg₁, hz]
  change _ = d.puncture 0 * rawCayleyPoint q * Complex.exp
    ((((rotationAngle d - ((firstArgument q).arg + (secondArgument q).arg) /
      (1 + 1 : ℝ)) : ℝ) : ℂ) * I)
  norm_num [expandedUnaryStripValue, q]

/-- All compactified values lie in the closed disc, including both asymptotes. -/
theorem expandedUnaryStripValue_mem (d : PolygonDomain 1) (z : Square) :
    expandedUnaryStripValue (d, z) ∈ closedDisc := by
  have hc : Continuous (fun z : Square ↦ expandedUnaryStripValue (d, z)) :=
    continuous_expandedUnaryStripValue.comp (continuous_const.prodMk continuous_id)
  have hClosed : IsClosed ((fun z : Square ↦ expandedUnaryStripValue (d, z)) ⁻¹' closedDisc) :=
    Metric.isClosed_closedBall.preimage hc
  have hd : DenseRange (fun p : ℝ × ChordInterval ↦ (stripParameter p.1, p.2)) :=
    denseRange_stripParameter.prodMap denseRange_id
  apply closure_minimal _ hClosed (hd z)
  rintro _ ⟨⟨s,t⟩,rfl⟩
  change expandedUnaryStripValue (d, (stripParameter s, t)) ∈ closedDisc
  rw [expandedUnaryStripValue_eq]
  let z : d.surface := ⟨unaryFullStripChart d (s,t), (unaryFullStripChart_bijOn d).mapsTo t.property⟩
  rw [← expandedSourceMap_coe d z]
  exact (expandedSourceMap d z).property

/-- The actual compactified source readout is joint in the original marked
angles and the native compactified strip point. -/
def expandedUnaryStripMap : C(PolygonDomain 1 × Square, closedDisc) :=
  ⟨fun p ↦ ⟨expandedUnaryStripValue p, expandedUnaryStripValue_mem p.1 p.2⟩,
    continuous_expandedUnaryStripValue.subtype_mk _⟩

end JainFirst.Floer.UnaryStrip
