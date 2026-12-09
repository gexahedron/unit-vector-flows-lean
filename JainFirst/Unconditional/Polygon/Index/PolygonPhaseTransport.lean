module

public import JainFirst.Unconditional.Polygon.Index.PolygonCollapseSourceBase
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.MaslovFrames
public import JainFirst.Unconditional.Polygon.Caps.Excision.TotallyRealFrames
public import JainFirst.DeterminantSquareSection
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import all JainFirst.Unconditional.Polygon.Caps.Excision.TotallyRealFrames

/-! Read the Maslov phase after transporting local real bases and changing frames. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.DiscSobolev
  JainFirst.Unconditional.Polygon.Caps.Degree JainFirst.Unconditional.Polygon.Caps.Excision

section TransportedPhase

open scoped ComplexConjugate unitInterval

variable {r : ℕ}
local notation "CX" => (Fin r → ℂ)
local notation "OP" => (CX →L[ℝ] CX)
local notation "TR" => IsMaximalTotallyReal (imagUnit r)

/-- The basis of a totally real plane reads its Maslov phase by the literal
complex determinant. -/
private theorem maslovPhase_eq_basisFrame_det {L : Submodule ℝ CX} (hL : TR L)
    {b : Fin r → CX} (hi : LinearIndependent ℝ b) (hs : Submodule.span ℝ (range b) = L) :
    realSubspace_isMaximalTotallyReal.maslovPhase hL =
      (basisFrame b).det / conj (basisFrame b).det := by
  have hinj := basisFrame_injective hi (hs.symm ▸ hL)
  let A := LinearEquiv.ofInjectiveEndo (basisFrame b).toLinearMap hinj
  have he : (realSubspace r).map ((A : CX →ₗ[ℂ] CX).restrictScalars ℝ) = L :=
    (map_realSubspace_basisFrame b).trans hs
  rw [realSubspace_isMaximalTotallyReal.maslovPhase_congr hL
    (realSubspace_isMaximalTotallyReal.map_linearEquiv A) he.symm,
    realSubspace_isMaximalTotallyReal.maslovPhase_map]
  rfl

/-- In a continuous family of real isomorphisms, the phase after transporting
the given analytic local bases is jointly continuous. -/
theorem continuous_maslovPhase_of_transport {A : Type} [TopologicalSpace A]
    (L : Circle → Submodule ℝ CX) (hL : HasLocalSmoothBases L) (T : C(A × Circle, OP))
    (hT : ∀ p, Injective (T p)) (h : ∀ p : A × Circle, TR ((L p.2).map (T p).toLinearMap)) :
    Continuous (fun p ↦ realSubspace_isMaximalTotallyReal.maslovPhase (h p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨U,hU,hp,b,hb,hbasis⟩ := hL p.2
  let S : Set (A × Circle) := (fun q : A × Circle ↦ (q.2 : ℂ)) ⁻¹' U
  let v (q : A × Circle) (j : Fin r) : CX := T q (b q.2 j)
  have hS : S ∈ 𝓝 p := (hU.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds hp
  have hc : ContinuousOn v S := by
    apply continuousOn_pi.mpr
    intro j
    have hb' : ContinuousOn (fun q : A × Circle ↦ b q.2) S :=
      hb.continuousOn.comp (continuous_subtype_val.comp continuous_snd).continuousOn (fun _ qS ↦ qS)
    exact T.continuous.continuousOn.clm_apply ((continuous_apply j).comp_continuousOn hb')
  have hspan (q : A × Circle) (hq : q ∈ S) :
      Submodule.span ℝ (range (v q)) = (L q.2).map (T q).toLinearMap := by
    rw [← (hbasis q.2 hq).2, Submodule.map_span, ← Set.range_comp]
    rfl
  have hind (q : A × Circle) (hq : q ∈ S) : LinearIndependent ℝ (v q) :=
    ((hbasis q.2 hq).1.map' (T q).toLinearMap (LinearMap.ker_eq_bot.mpr (hT q)))
  let d (q : A × Circle) := (basisFrame (v q)).det
  have hd : ContinuousAt d p :=
    (ContinuousLinearMap.continuous_det.comp (basisFrameL r).continuous).continuousAt.comp
      (hc.continuousAt hS)
  have hd₀ : d p ≠ 0 := by
    change LinearMap.det (basisFrame (v p)).toLinearMap ≠ 0
    let A := LinearEquiv.ofInjectiveEndo (basisFrame (v p)).toLinearMap
      (basisFrame_injective (hind p hp) ((hspan p hp).symm ▸ h p))
    have hdet := (LinearEquiv.det A).ne_zero
    rw [LinearEquiv.coe_det] at hdet
    exact hdet
  have hq := hd.div (Complex.continuous_conj.continuousAt.comp hd) (by simpa using hd₀)
  refine hq.congr (Filter.eventually_of_mem hS fun q hqS ↦ ?_)
  exact (maslovPhase_eq_basisFrame_det (h q) (hind q hqS) (hspan q hqS)).symm

/-- Once planes are identified in the physical gauge, the two selected
homotopies on the analytic circle preserve the endpoint winding. -/
theorem cappedMaslov_eq_degree_of_transport
    (L : TotallyRealLoop CX) (hL : HasLocalSmoothBases (circlePlanes L))
    (T : C((ChordInterval ⊕ ChordInterval) × Circle, OP)) (hT : ∀ p, Injective (T p))
    (h : ∀ p : (ChordInterval ⊕ ChordInterval) × Circle,
      TR ((circlePlanes L p.2).map (T p).toLinearMap))
    (hstart : ∀ w, T (Sum.inl 1,w) = ContinuousLinearMap.id ℝ CX)
    (hjoin : ∀ w, T (Sum.inl 0,w) = T (Sum.inr 1,w))
    (b phase : C(Circle, Circle)) (hb : Circle.degree b.toBasedLoop = 1)
    (hfinish : ∀ w, (phase (b w) : ℂ) = realSubspace_isMaximalTotallyReal.maslovPhase (h (Sum.inr 0,w))) :
    L.maslovIndex = Circle.degree phase.toBasedLoop := by
  let η (p : (ChordInterval ⊕ ChordInterval) × Circle) :=
    realSubspace_isMaximalTotallyReal.maslovPhase (h p)
  have hη : Continuous η := continuous_maslovPhase_of_transport _ hL T hT h
  let F : C((ChordInterval ⊕ ChordInterval) × Circle, Circle) :=
    ⟨fun p ↦ ⟨η p, mem_sphere_zero_iff_norm.mpr (realSubspace_isMaximalTotallyReal.norm_maslovPhase (h p))⟩,
      hη.subtype_mk _⟩
  let E (i : ChordInterval ⊕ ChordInterval) : C(Circle, Circle) :=
    F.comp ⟨fun w ↦ (i,w),continuous_const.prodMk continuous_id⟩
  have hindex : L.maslovIndex = Circle.degree (E (Sum.inl 1)).toBasedLoop := by
    apply L.maslovIndex_eq_degree realSubspace_isMaximalTotallyReal
    intro t
    rw [ContinuousMap.toBasedLoop_apply]
    change η (Sum.inl 1, unitToCircle t) = _
    unfold η
    apply realSubspace_isMaximalTotallyReal.maslovPhase_congr
    rw [hstart]
    change (circlePlanes L (unitToCircle t)).map LinearMap.id = L t
    rw [Submodule.map_id, circlePlanes_unitToCircle]
  have hE (f : ChordInterval → ChordInterval ⊕ ChordInterval) (hf : Continuous f) :
      Circle.degree (E (f 0)).toBasedLoop = Circle.degree (E (f 1)).toBasedLoop := by
    let H : C(ChordInterval × ChordInterval, Circle) :=
      F.comp ⟨fun p ↦ (f p.1,unitToCircle p.2),
        (hf.comp continuous_fst).prodMk (unitToCircle.continuous.comp continuous_snd)⟩
    exact Circle.degree_eq_of_homotopy _ _ H
      (fun t ↦ by rw [ContinuousMap.toBasedLoop_apply]; rfl)
      (fun t ↦ by rw [ContinuousMap.toBasedLoop_apply]; rfl)
      (fun s ↦ by simp [H,unitToCircle_zero,unitToCircle_one])
  have hmid : E (Sum.inl 0) = E (Sum.inr 1) := by
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    change η (Sum.inl 0,w) = η (Sum.inr 1,w)
    unfold η
    exact realSubspace_isMaximalTotallyReal.maslovPhase_congr _ _ (by rw [hjoin])
  have hlast : E (Sum.inr 0) = phase.comp b := by
    apply ContinuousMap.ext
    intro w
    exact Subtype.ext (hfinish w).symm
  rw [hindex, ← hE Sum.inl continuous_inl, hmid, ← hE Sum.inr continuous_inr,
    hlast, circleDegree_comp_of_one _ _ hb]

end TransportedPhase

section TransportedGauge

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : ℕ} {S : Type} [TopologicalSpace S] {e : Type} [TopologicalSpace e]
local notation "CX" => (Fin r → ℂ)
local notation "Par" => (ChordInterval ⊕ ChordInterval)

/-- Read any gauge in the fixed comparison gauge at the same filled point. -/
@[expose] def transportedGauge (F : C(Par × S, V →L[ℝ] CX)) (b : C(e,S)) :
    Par × e → CX →L[ℝ] CX :=
  fun p ↦ F (p.1,b p.2) ∘L (F (Sum.inl 1,b p.2)).inverse

theorem continuous_transportedGauge (F : C(Par × S, V →L[ℝ] CX)) (b : C(e,S))
    (hF : ∀ w, (F (Sum.inl 1,w)).IsInvertible) : Continuous (transportedGauge F b) := by
  have h := F.continuous.comp (continuous_fst.prodMk (b.continuous.comp continuous_snd))
  have h0 : Continuous (fun p : Par × e ↦ F (Sum.inl 1,b p.2)) :=
    F.continuous.comp (continuous_const.prodMk (b.continuous.comp continuous_snd))
  have hi : Continuous (fun p : Par × e ↦ (F (Sum.inl 1,b p.2)).inverse) :=
    h0.clm_inverse fun p ↦ hF (b p.2)
  exact h.clm_comp hi

theorem transportedGauge_map (F : C(Par × S, V →L[ℝ] CX)) (b : C(e,S))
    (hF : ∀ w, (F (Sum.inl 1,w)).IsInvertible) (p : Par × e) (L : Submodule ℝ V) :
    (L.map (F (Sum.inl 1,b p.2)).toLinearMap).map (transportedGauge F b p).toLinearMap =
      L.map (F (p.1,b p.2)).toLinearMap := by
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro v
  change F (p.1,b p.2) ((F (Sum.inl 1,b p.2)).inverse (F (Sum.inl 1,b p.2) v)) = F (p.1,b p.2) v
  rw [(hF _).inverse_apply_self]

end TransportedGauge

section ScalarReadout

open Bundle CategoryTheory
open scoped ComplexConjugate

theorem realForm_map_complexEquiv {E E' : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E] [NormedSpace ℂ E'] {L : Submodule ℝ E}
    (hL : IsComplexRealForm L) (e : E ≃ₗ[ℂ] E') :
    IsComplexRealForm (L.map ((e : E →ₗ[ℂ] E').restrictScalars ℝ)) := by
  have hcomm : ((LinearMap.lsmul ℂ E' Complex.I).restrictScalars ℝ).comp
      ((e : E →ₗ[ℂ] E').restrictScalars ℝ) =
        ((e : E →ₗ[ℂ] E').restrictScalars ℝ).comp
          ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) :=
    LinearMap.ext fun v ↦ (e.map_smul Complex.I v).symm
  change IsMaximalTotallyReal ((LinearMap.lsmul ℂ E' Complex.I).restrictScalars ℝ) _
  rw [isMaximalTotallyReal_iff, ← Submodule.map_comp, hcomm, Submodule.map_comp]
  exact Submodule.isCompl_map (e.restrictScalars ℝ) hL.isCompl

/-- The determinant phase is unchanged by a simultaneous complex change
of coordinates of its two real planes. -/
theorem maslovPhase_map_coordinate_equiv {E E' : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E] [NormedSpace ℂ E'] {L P : Submodule ℝ E}
    (hL : IsComplexRealForm L) (hP : IsComplexRealForm P) (e : E ≃ₗ[ℂ] E') :
    (realForm_map_complexEquiv hL e).maslovPhase (realForm_map_complexEquiv hP e) = hL.maslovPhase hP := by
  obtain ⟨A,hA⟩ := hL.exists_linearEquiv_map_eq hP
  let B : E' ≃ₗ[ℂ] E' := e.symm.trans (A.trans e)
  let hL' := realForm_map_complexEquiv hL e
  let hP' := realForm_map_complexEquiv hP e
  have he : (L.map ((e : E →ₗ[ℂ] E').restrictScalars ℝ)).map
      ((B : E' →ₗ[ℂ] E').restrictScalars ℝ) = P.map ((e : E →ₗ[ℂ] E').restrictScalars ℝ) := by
    rw [← hA, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro v
    change e (A (e.symm (e v))) = e (A v)
    rw [e.symm_apply_apply]
  change hL'.maslovPhase hP' = _
  rw [hL'.maslovPhase_congr hP' (hL'.map_linearEquiv B) he.symm, IsMaximalTotallyReal.maslovPhase_map,
    hL.maslovPhase_congr hP (hL.map_linearEquiv A) hA.symm, IsMaximalTotallyReal.maslovPhase_map]
  have hdet : LinearMap.det (B : E' →ₗ[ℂ] E') = LinearMap.det (A : E →ₗ[ℂ] E) :=
    LinearMap.det_conj (A : E →ₗ[ℂ] E) e
  rw [hdet]

end ScalarReadout

end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.continuous_maslovPhase_of_transport
#print axioms JainFirst.Unconditional.Polygon.Index.cappedMaslov_eq_degree_of_transport
#print axioms JainFirst.Unconditional.Polygon.Index.continuous_transportedGauge
#print axioms JainFirst.Unconditional.Polygon.Index.transportedGauge_map
#print axioms JainFirst.Unconditional.Polygon.Index.realForm_map_complexEquiv
#print axioms JainFirst.Unconditional.Polygon.Index.maslovPhase_map_coordinate_equiv
