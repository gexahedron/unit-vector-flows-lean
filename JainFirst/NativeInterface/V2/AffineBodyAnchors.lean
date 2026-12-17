module

public import JainFirst.NativeInterface.V2.AffineTreeBodyCharts
public import JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.NormalizedDomainChart
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.Analysis

/-!
The moving representative body charts fix the output, the first input,
and the last input. Their first and last finite Cayley coordinates therefore
serve as fixed anchors for recovering affine component rescalings.
-/

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

theorem componentBodyChart_angle_anchor {n : ℕ} (d : Domain n) (h : 2 ≤ n) (t : Fin (n - 2) → ℝ)
    (i : Fin (n + 1)) (hi : i = 0 ∨ i.val = 1 ∨ i = Fin.last n) :
    (componentBodyChart d h t).angle i = d.angle i := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      let e := stableNormalizedDomain h d
      let x := normalizedDomainFromCoordinates (k := k) t
      let g := (stableNormalizer h d).symm
      have hAnchor : x.val.angle i = e.val.angle i := by
        rcases hi with rfl | hi | rfl
        · exact x.property.1.trans e.property.1.symm
        · exact (x.property.2.2 i hi).trans (e.property.2.2 i hi).symm
        · exact x.property.2.1.trans e.property.2.1.symm
      change anchoredAngle g (d.angle 0) (x.val.angle i) = d.angle i
      rw [hAnchor]
      exact anchoredAngle_at_reference d e g (stableNormalizer_inv_puncture h d) i

theorem componentBodyChart_finiteCoordinate_anchor {n : ℕ} (d : Domain n) (h : 2 ≤ n)
    (t : Fin (n - 2) → ℝ) (i : Fin n) (hi : i.val = 0 ∨ i.val + 1 = n) :
    MarkedAffineSplice.finiteCoordinate (componentBodyChart d h t) i = MarkedAffineSplice.finiteCoordinate d i := by
  have hs : i.succ = 0 ∨ i.succ.val = 1 ∨ i.succ = Fin.last n := by
    rcases hi with hi | hi
    · exact Or.inr (Or.inl (by simp only [Fin.val_succ, hi, zero_add]))
    · exact Or.inr (Or.inr (Fin.ext (by simpa only [Fin.val_succ, Fin.val_last] using hi)))
  simp only [MarkedAffineSplice.finiteCoordinate,
    componentBodyChart_angle_anchor d h t i.succ hs,
    componentBodyChart_angle_anchor d h t 0 (Or.inl rfl)]

namespace DomainTree

variable {O : Type}

theorem bodyDomains_finiteCoordinate_anchor (T : DomainTree O) (hT : T.Valid) (t : Fin T.bodyCount → ℝ)
    (v : Fin (T.edges + 1)) (i : Fin (T.arity v)) (hi : i.val = 0 ∨ i.val + 1 = T.arity v) :
    MarkedAffineSplice.finiteCoordinate (T.bodyDomains hT t v) i = MarkedAffineSplice.finiteCoordinate (T.domain v) i :=
  componentBodyChart_finiteCoordinate_anchor (T.domain v) (hT.1 v) _ i hi

theorem bodyDomains_continuous (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) :
    Continuous (fun t ↦ T.bodyDomains hT t v) :=
  continuous_induced_rng.mpr (bodyDomains_angle_contDiff T hT v).continuous

end DomainTree

end JainFirst.NativeInterface.V2
