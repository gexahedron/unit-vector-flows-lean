module

public import JainFirst.NativeInterface.V2.AffineBodyParent
public import JainFirst.NativeInterface.V2.AffineTreeWidths
public import JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
public import JainFirst.NativeInterface.V2.StableNormalization
public import JainFirst.NativeInterface.V2.AffineSpliceCoordinates
public import JainFirst.NativeInterface.V2.AffineEdgeRelative
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The constant first input and the actual assembled width determine the
three-anchor normalizer of the sewn parent in its output half-plane.
-/

open Complex Function Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

/-- The signed affine reframe with the two normalized finite anchors. -/
def normalizeUpperCoordinate (a width : ℝ) (w : ℂ) : ℂ :=
  (triangleCayleyCoordinate normalizedTriangle 1 : ℂ) +
    ((((triangleCayleyCoordinate normalizedTriangle 2 - triangleCayleyCoordinate normalizedTriangle 1) / width) : ℝ) : ℂ) *
      (w - (a : ℂ))

theorem normalizeUpperCoordinate_im_nonneg {a width : ℝ} (hwidth : 0 < width) {w : ℂ}
    (hw : 0 ≤ w.im) : 0 ≤ (normalizeUpperCoordinate a width w).im := by
  unfold normalizeUpperCoordinate
  simp only [add_im, ofReal_im, mul_im, ofReal_re, sub_im, sub_zero, zero_mul, add_zero, zero_add]
  exact mul_nonneg (div_pos (sub_pos.mpr (triangleCayleyCoordinate_lt normalizedTriangle)) hwidth).le hw

private theorem frameFirstCoordinate {n : ℕ} (h : 2 ≤ n) (d : Domain n) :
    triangleCayleyCoordinate (frameTriangle h d) 1 = finiteCoordinate d (⟨0, by omega⟩ : Fin n) := rfl

private theorem frameLastCoordinate {n : ℕ} (h : 2 ≤ n) (d : Domain n) :
    triangleCayleyCoordinate (frameTriangle h d) 2 = finiteCoordinate d (last (by omega : 1 ≤ n)) := by
  have hLast : (last (by omega : 1 ≤ n)).succ = Fin.last n := by
    apply Fin.ext
    change n - 1 + 1 = n
    omega
  change boundaryCayleyCoordinate (d.angle (Fin.last n) - d.angle 0) =
    boundaryCayleyCoordinate (d.angle (last (by omega : 1 ≤ n)).succ - d.angle 0)
  rw [hLast]

/-- The existing three-mark normalizer is this real affine formula in the
actual output half-plane of any stable polygon. -/
theorem stableNormalizer_eq_normalizeUpperCoordinate {n : ℕ} (h : 2 ≤ n) (d : Domain n)
    {z : ℂ} (hz : z ∈ d.surface) :
    (stableNormalizer h d).toFun z =
      let w := normalizeUpperCoordinate (finiteCoordinate d ⟨0, by omega⟩)
        (inputWidth d (by omega : 1 ≤ n)) (outputHalfPlaneCoordinate d z)
      (w - I) / (w + I) := by
  let B := frameTriangle h d
  let k := triangleGaugeScale B normalizedTriangle
  let b := triangleGaugeShift B normalizedTriangle
  let w := outputHalfPlaneCoordinate d z
  have hw : 0 ≤ w.im := outputHalfPlaneCoordinate_im_nonneg d hz
  have hF := DomainTree.outputFrame_on_surface hz
  have hO : StableExtraction.rotationDisc (B.puncture 0) (norm_puncture B 0) =
      (outputFrame d).symm := rfl
  have hIm : 0 ≤ ((k : ℂ) * w).im := by
    simpa only [mul_im, ofReal_im, ofReal_re, zero_mul, add_zero] using
      mul_nonneg (triangleGaugeScale_pos B normalizedTriangle).le hw
  have hk : k = (triangleCayleyCoordinate normalizedTriangle 2 - triangleCayleyCoordinate normalizedTriangle 1) /
      inputWidth d (by omega : 1 ≤ n) := by
    dsimp only [k, B, triangleGaugeScale]
    rw [frameFirstCoordinate, frameLastCoordinate]
    rfl
  have hb : b = triangleCayleyCoordinate normalizedTriangle 1 - k * finiteCoordinate d
      (⟨0, by omega⟩ : Fin n) := by
    dsimp only [b, triangleGaugeShift]
    rw [frameFirstCoordinate]
  change (triangleGauge B normalizedTriangle).toFun z = _
  simp only [triangleGauge, DiscAutomorphism.trans, Function.comp_apply]
  rw [hO]
  have hFrame : ((outputFrame d).symm.symm).toFun z = (outputFrame d).toFun z := rfl
  rw [hFrame]
  simp only [StableExtraction.rotationDisc, triangle_puncture_0, one_mul]
  rw [scaleDisc_eq_cayley _ _ hF.2]
  change (translateDisc b).toFun (cayley ((k : ℂ) * w)) =
    cayley (normalizeUpperCoordinate (finiteCoordinate d ⟨0, by omega⟩) (inputWidth d (by omega : 1 ≤ n)) w)
  have ht : (translateDisc b).toFun (cayley ((k : ℂ) * w)) =
      cayley ((k : ℂ) * w + (b : ℂ)) := translateDisc_cayley b hIm
  rw [ht]
  congr 1
  rw [hb, hk, normalizeUpperCoordinate]
  push_cast
  ring

namespace DomainTree

open EdgeContraction

variable {O : Type}

theorem sewnArity_stable (T : DomainTree O) (hT : T.Valid) : 2 ≤ T.sewnArity := by
  let p := T.unitSewingParameter 0
  let hp := T.unitSewingParameter_positive 0
  let A := (T.affineContract hT p (fun e ↦ (hp e).le)).contraction
  have h := A.valid.1 0
  exact affineContract_positive_root_arity T hT p hp ▸ h

private theorem affineBounded_origin_first (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel) :
    let A := (affineBounded fuel T hT p hp hF).contraction
    ∀ w, A.tree.firstFiniteCoordinate A.valid w = T.firstFiniteCoordinate hT (A.origin w) := by
  dsimp only
  induction fuel generalizing T with
  | zero =>
    rw [affineBounded]
    intro w
    rfl
  | succ fuel ih =>
    classical
    by_cases hall : ∀ e, p e = 0
    · rw [affineBounded, dite_eq_left hall]
      intro w
      rfl
    · rw [affineBounded, dite_eq_right hall]
      let a := greatestSewn T p hall
      let r := oneNodeScale (p a)
      have hr : 0 < r := oneNodeScale_pos (greatestSewn_pos T p hp hall)
      have hr' : r < 1 / 2 := (oneNodeScale_lt _).trans (by norm_num)
      let A := (singleAffineContraction T hT a r hr hr').contraction
      let U := A.tree
      let q (e : Fin U.edges) := p (A.retained e).val
      have hq (e : Fin U.edges) : 0 ≤ q e := hp _
      have hFuel : U.edges ≤ fuel := by
        change T.edges - 1 ≤ fuel
        omega
      let B := (affineBounded fuel U A.valid q hq hFuel).contraction
      intro w
      let v := B.origin w
      let u := A.origin v
      change B.tree.firstFiniteCoordinate B.valid w = T.firstFiniteCoordinate hT u
      rw [ih U A.valid q hq hFuel w]
      have hu : u ≠ a.succ := (retainedVertices a v).property
      have h := single_first_coordinate hT a r hr hr' u hu
      change U.firstFiniteCoordinate A.valid (A.vertex u) = _ at h
      rwa [A.vertex_origin v] at h

/-- Each retained origin determines the first finite mark of its actual
contracted component, including on partially sewn faces. -/
theorem affineContract_origin_first (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) :
    let A := (T.affineContract hT p hp).contraction
    ∀ w, A.tree.firstFiniteCoordinate A.valid w = T.firstFiniteCoordinate hT (A.origin w) :=
  affineBounded_origin_first T.edges T hT p.1 hp le_rfl

/-- The affine parent has the original root's first coordinate and the
recursive width actually attained by its rightmost input. -/
theorem affineParentDomain_anchors (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    let D := T.affineParentDomain hT p hp
    let h := (by decide : 1 ≤ 2).trans (T.sewnArity_stable hT)
    finiteCoordinate D ⟨0, h⟩ = T.firstFiniteCoordinate hT 0 ∧
      inputWidth D h = T.assembledWidth hT p.1 0 := by
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := (T.affineContract hT p hnn).contraction
  let h := (by decide : 1 ≤ 2).trans (T.sewnArity_stable hT)
  dsimp only
  have hD := (affineParentDomain_heq T hT p hp).symm
  have hAr := (affineContract_positive_root_arity T hT p hp).symm
  have h₁ := affineContract_origin_first T hT p hnn 0
  have h₂ := affineContract_width T hT p hnn 0
  rw [A.origin_zero] at h₁ h₂
  exact ⟨(finiteCoordinate_eq_of_heq hAr hD (hi := rfl)).trans h₁,
    (inputWidth_eq_of_heq hAr hD h ((by decide : 1 ≤ 2).trans (A.valid.1 0))).trans h₂⟩

/-- The same anchors on the typed parent of the actual moving body tree. -/
theorem affineBodyPositiveDomain_anchors (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let d := T.bodyDomains hT p.2
    let U := T.withComponentDomains d
    let hU := withComponentDomains_valid hT d
    let h := (by decide : 1 ≤ 2).trans (T.sewnArity_stable hT)
    finiteCoordinate (T.affineBodyPositiveDomain hT p hp) ⟨0, h⟩ = U.firstFiniteCoordinate hU 0 ∧
      inputWidth (T.affineBodyPositiveDomain hT p hp) h = U.assembledWidth hU p.1 0 := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let h := (by decide : 1 ≤ 2).trans (T.sewnArity_stable hT)
  dsimp only
  have hD := (affineBodyPositiveDomain_heq T hT p hp).symm
  have hAr := (withComponentDomains_sewnArity T d).symm
  obtain ⟨h₁, h₂⟩ := affineParentDomain_anchors U hU p hp
  exact ⟨(finiteCoordinate_eq_of_heq hAr hD (hi := rfl)).trans h₁,
    (inputWidth_eq_of_heq hAr hD h ((by decide : 1 ≤ 2).trans (U.sewnArity_stable hU))).trans h₂⟩

end DomainTree
end JainFirst.NativeInterface.V2
