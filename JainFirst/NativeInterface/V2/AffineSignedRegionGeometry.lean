module

public import JainFirst.NativeInterface.V2.AffineRawCutsPositive
public import JainFirst.NativeInterface.V2.AffineRawCutRegularity
public import JainFirst.NativeInterface.V2.AffineRawCutsNodal
public import JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffineRawCutsPositive
import all JainFirst.NativeInterface.V2.AffineRawCutRegularity
import all JainFirst.NativeInterface.V2.AffineRawCutsNodal
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineRawTreeCuts
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineRootGauge
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
Signed open cut regions contain the whole deepest corner and have exactly
the prescribed genuine cut and disc automorphism on every positive fibre.
-/

open Complex Set TauCeti
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- The signed affine scale of every original gluing coordinate. -/
def affineSewingScales {q b : ℕ} (p : SewingParameters q b) : Fin q → ℝ := fun e ↦ oneNodeScale (p.1 e)

theorem contDiff_affineSewingScales {q b : ℕ} (e : Fin q) :
    ContDiff ℝ ∞ (fun p : SewingParameters q b ↦ affineSewingScales p e) :=
  contDiff_oneNodeScale.comp ((contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) e).comp contDiff_fst)

theorem affineSewingScales_nodal {q b : ℕ} {p : SewingParameters q b} (h : SewingNodal p) (e : Fin q) :
    affineSewingScales p e = 0 := by
  unfold affineSewingScales
  rw [h e, oneNodeScale_zero]

/-- At zero scales every original punctured fibre occurs in the signed region. -/
theorem rawDiscCutRegion_nodal {E : Type*} (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (r : E → Fin T.edges → ℝ) (v : Fin (T.edges + 1))
    (p : E) (hp : ∀ e, r p e = 0) :
    {z | (p, z) ∈ T.rawDiscCutRegion hT d r v} = (d p v).surface := by
  ext z
  constructor
  · exact fun hz ↦ hz.1
  · intro hz
    let xs : T.RawFiniteMarks := fun w ↦ finiteCoordinate (d p w)
    let w := outputHalfPlaneCoordinate (d p v) z
    have hs : T.RawMarksSeparated xs :=
      ⟨fun j ↦ (coordinate_strictMono (d p j)).monotone,
        fun e _ h ↦ (coordinate_strictMono (d p (T.parent e))).injective h⟩
    have hw : T.RawPointAway xs v w := by
      intro e he
      subst v
      exact outputHalfPlaneCoordinate_ne_mark (d p (T.parent e)) hz (T.slot e)
    have hIm : 0 ≤ w.im := outputHalfPlaneCoordinate_im_nonneg (d p v) hz
    have h := rawCutEval_zero T.edges T hT xs hs v w hw hIm
    have hEq : T.rawDiscCutEval hT d r v p z = rawCutEval T.edges T hT xs (fun _ ↦ 0) v w := by
      unfold rawDiscCutEval
      rw [funext hp]
    exact ⟨hz, hEq.symm ▸ h.1, hEq.symm ▸ add_I_ne_zero_of_im_nonneg h.2⟩

/-- The signed region agrees with the checked moving affine cuts whenever all scales are positive. -/
theorem rawDiscCutRegion_positive (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (d : SewingParameters T.edges b → ∀ v, Domain (T.arity v))
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    let U := T.withComponentDomains (d p)
    let hU := withComponentDomains_valid hT (d p)
    {z | (p, z) ∈ T.rawDiscCutRegion hT d affineSewingScales v} =
      (U.affineCutFamily hU p (fun e ↦ (hp e).le)).region v := by
  let U := T.withComponentDomains (d p)
  let hU := withComponentDomains_valid hT (d p)
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := U.affineContract hU p hnn
  let C := U.affineCutFamily hU p hnn
  dsimp only
  ext z
  constructor
  · rintro ⟨hz, hA, _⟩
    exact (rawCutEval_positive_geometry T hT (d p) p hp v z hz).1.mp hA
  · intro hz
    have hzS : z ∈ (d p v).surface := C.region_subset_surface v hz
    have h := rawCutEval_positive_geometry T hT (d p) p hp v z hzS
    have hA := h.1.mpr hz
    let e := A.contraction.tree.domain (A.contraction.vertex v)
    have hIm := outputHalfPlaneCoordinate_im_nonneg e (C.mapsTo v hz)
    have hpole := add_I_ne_zero_of_im_nonneg hIm
    refine ⟨hzS, hA, ?_⟩
    change (T.rawDiscCutEval hT d affineSewingScales v p z).point + I ≠ 0
    exact (h.2 hA).symm ▸ hpole

/-- On the actual positive cut the signed extension is exactly the affine contraction gauge. -/
theorem rawDiscCutEmbed_eq_affineContract (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (d : SewingParameters T.edges b → ∀ v, Domain (T.arity v))
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    let U := T.withComponentDomains (d p)
    let hU := withComponentDomains_valid hT (d p)
    EqOn (T.rawDiscCutEmbed hT d affineSewingScales v p) ((U.affineContract hU p (fun e ↦ (hp e).le)).gauge v).toFun
      {z | (p, z) ∈ T.rawDiscCutRegion hT d affineSewingScales v} := by
  let U := T.withComponentDomains (d p)
  let hU := withComponentDomains_valid hT (d p)
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := U.affineContract hU p hnn
  let C := U.affineCutFamily hU p hnn
  dsimp only
  intro z hz
  have hCut : z ∈ C.region v := by rwa [← rawDiscCutRegion_positive T hT d v p hp]
  obtain ⟨hS, hA, _⟩ := hz
  change T.rawDiscCutEmbed hT d affineSewingScales v p z = (A.gauge v).toFun z
  by_cases hzero : T.edges = 0
  · rw [rawDiscCutEmbed, ite_eq_left hzero]
    have h := U.affinePathEmbed_eq_actual hU p hp v hS
    rwa [affinePathEmbed, ite_eq_left (show U.edges = 0 from hzero)] at h
  · rw [rawDiscCutEmbed, ite_eq_right hzero]
    have h := rawCutEval_positive_geometry T hT (d p) p hp v z hS
    let e := A.contraction.tree.domain (A.contraction.vertex v)
    let y := (A.gauge v).toFun z
    have hPoint : (T.rawDiscCutEval hT d affineSewingScales v p z).point = outputHalfPlaneCoordinate e y := h.2 hA
    have hF := outputFrame_on_surface (C.mapsTo v hCut)
    have hv : A.contraction.vertex v = 0 := affinePositiveVertex_eq_zero U hU p hp (A.contraction.vertex v)
    have hOut : e.puncture 0 = 1 := by
      dsimp only [e]
      rw [hv]
      exact affineContract_positive_output U hU p hp (Nat.pos_of_ne_zero hzero)
    rw [hPoint, outputHalfPlaneCoordinate, cayley_inverseCayley hF.2, outputFrame_toFun_eq, hOut, inv_one, one_mul]

/-- In the fixed-component family, the actual positive total cut is relatively open. -/
theorem isOpen_affineSewingPatch_positiveRegion (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (v : Fin (T.edges + 1)) :
    IsOpen {w : {q : SewingParameters T.edges b × ℂ | q.2 ∈ (T.domain v).surface} |
      SewingPositive w.val.1 ∧ w.val ∈ (T.affineSewingPatch hT b v).region} := by
  let S := {w : SewingParameters T.edges b × ℂ | w.2 ∈ (T.domain v).surface}
  let R := T.rawDiscCutRegion hT (fun _ : SewingParameters T.edges b ↦ T.domain) affineSewingScales v
  let P := {w : S | SewingPositive w.val.1}
  have hP : IsOpen P := by
    have heq : P = ⋂ e : Fin T.edges, {w : S | 0 < w.val.1.1 e} := by
      ext w
      simp only [P, SewingPositive, mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isOpen_iInter_of_finite fun e ↦ isOpen_lt continuous_const
      ((continuous_apply e).comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
  have hR : IsOpen {w : S | w.val ∈ R} :=
    isOpen_rawDiscCutRegion T hT (fun _ ↦ T.domain) affineSewingScales v (fun _ ↦ contDiff_const)
      contDiff_affineSewingScales
  have hEq : {w : S | SewingPositive w.val.1 ∧ w.val ∈ (T.affineSewingPatch hT b v).region} =
      P ∩ {w : S | w.val ∈ R} := by
    ext w
    change (SewingPositive w.val.1 ∧ w.val ∈ (T.affineSewingPatch hT b v).region) ↔
      (SewingPositive w.val.1 ∧ w.val ∈ R)
    apply and_congr_right
    intro hp
    let p := w.val.1
    let z := w.val.2
    change z ∈ {z | (p, z) ∈ (T.affineSewingPatch hT b v).region} ↔ z ∈ {z | (p, z) ∈ R}
    rw [affineSewingPatch_region_eq T hT v p (fun e ↦ (hp e).le), rawDiscCutRegion_positive T hT (fun _ ↦ T.domain) v p hp]
    cases T
    rfl
  rw [hEq]
  exact hP.inter hR

end JainFirst.NativeInterface.V2.DomainTree
