module

public import JainFirst.Unconditional.TrineCoherentCorrections.Existence
public import JainFirst.Unconditional.TrineCoherentCorrections.Newton
public import JainFirst.Unconditional.TrineCoherentCorrections.PacketOffset
public import JainFirst.Pairwise.NativeTrineRestoredEquation

/-!
# Neck continuity of the selected zeros

For a pre-family (`TrineCoherentPreFamily`) whose radius lies below the radius `ρE` of the proved equation
continuity (`gluing-smoothness--trine-equation-continuity`, `LocalEquationContinuity`), the zeros of every
member, carried to the fixed source of any base neck by the source identifications, depend continuously
on the neck on the whole gauge neighbourhood (intersected with the family's ray).

* `continuousWithinAt_ambientZero`: at every base neck `t₀`, the abstract lemma
  `continuousAt_symm_sliceZero` applies, with the slice functionals of
  `gluing-uniqueness--trine-phase-slices` pulled back by the source identifications (continuous in dual
  norm: `left_dual_continuous`, `right_dual_continuous`; surjective at the base: `independent`), the
  equation pulled back to the fixed source (jointly continuous: `LocalEquationContinuity`, instantiated
  with the original packets and offsets, and, at necks below the original family, with any packet and its
  offset from `exists_originalOffset_of_packet`), the readers of the identifications and the uniform
  Newton constants of the pre-family. This gives continuity, within the ray, of the ambient readout of
  the zeros in the fixed raw-jet completion.
* `continuous_carried`: through the inverse ambient readers (continuous in operator norm), the zeros
  carried to the fixed source of any base neck are continuous on its whole gauge neighbourhood.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.StripGluing JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Y" => StripLp (E := TrineArcFibre) 4
local notation "Jet" => TrineArcFibre × TrineArcFibre × TrineArcFibre
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace TrineGluingWholeFeatures := FiniteDimensional.proper ℝ _

/-- Two linearly independent real functionals are jointly surjective. -/
theorem surjective_prod_of_linearIndependent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l r : E →L[ℝ] ℝ) (h : LinearIndependent ℝ ![l, r]) : Function.Surjective (l.prod r) := by
  by_contra hns
  have hlt : LinearMap.range ((l.prod r : E →L[ℝ] ℝ × ℝ) : E →ₗ[ℝ] ℝ × ℝ) < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ hns (LinearMap.range_eq_top.mp htop)
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hlin (a c : ℝ) : φ (a, c) = a * φ (1, 0) + c * φ (0, 1) := by
    have hsplit : ((a, c) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcomb : φ (1, 0) • l + φ (0, 1) • r = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : φ (l v, r v) = 0 := LinearMap.mem_ker.mp (hφ ⟨v, rfl⟩)
    rw [hlin] at hv
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply]
    linarith
  obtain ⟨hs, ht⟩ := LinearIndependent.pair_iff.mp h _ _ hcomb
  exact hφ0 (LinearMap.ext fun p ↦ by
    rw [show p = (p.1, p.2) from rfl, hlin, hs, ht, LinearMap.zero_apply]
    ring)

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}

namespace TrineCoherentPreFamily

variable (P : TrineCoherentPreFamily A hδ Csl)

/-- The ambient readout of the selected zeros of member `b`, on the ray of its source identifications. -/
def ambientZero (b : TrineHeightBrokenConfigurations D) (t : Ici (A.source_data b).neck) :
    Lp Jet 4 μ :=
  if h : P.neck ≤ (t : ℝ) then
    ((P.correction b (t : ℝ) h : Source (A.branches b).inverse (t : ℝ)) : Lp Jet 4 μ)
  else 0

theorem ambientZero_of_le (b : TrineHeightBrokenConfigurations D) (t : Ici (A.source_data b).neck)
    (h : P.neck ≤ (t : ℝ)) :
    P.ambientZero b t =
      ((P.correction b (t : ℝ) h : Source (A.branches b).inverse (t : ℝ)) : Lp Jet 4 μ) :=
  dite_eq_left h

theorem right_inverse_mem_slice (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (h : P.neck ≤ ℓ) (y : Y) :
    P.right_inverse b ℓ h y ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ :=
  (P.inverse_range b ℓ h).le ⟨y, rfl⟩

section BaseNeck

variable (b : TrineHeightBrokenConfigurations D) (t₀ : Ici (A.source_data b).neck)
  (J : Set ((A.source_data b).gauges t₀).neighborhood)

/-- The parameters near the base neck `t₀`: on the ray of the family and in the neighbourhood `J`. -/
def baseSet : Set (Ici (A.source_data b).neck) :=
  {t | P.neck ≤ (t : ℝ)} ∩
    {t | ∃ h : t ∈ ((A.source_data b).gauges t₀).neighborhood,
      (⟨t, h⟩ : ((A.source_data b).gauges t₀).neighborhood) ∈ J}

def baseNb (p : ↥(P.baseSet b t₀ J)) : ((A.source_data b).gauges t₀).neighborhood :=
  ⟨p.1, p.2.2.fst⟩

theorem continuous_baseNb : Continuous (P.baseNb b t₀ J) :=
  continuous_subtype_val.subtype_mk _

/-- The source identification from the base neck. -/
def baseG (p : ↥(P.baseSet b t₀ J)) :
    Source (A.branches b).inverse (t₀ : ℝ) ≃L[ℝ]
      Source (A.branches b).inverse ((p.1 : Ici (A.source_data b).neck) : ℝ) :=
  (A.source_data b).sourceEquiv hδ t₀ (P.baseNb b t₀ J p)

/-- Its reader in the fixed raw-jet completion. -/
def baseReader (p : ↥(P.baseSet b t₀ J)) :
    Source (A.branches b).inverse (t₀ : ℝ) →L[ℝ] Lp Jet 4 μ :=
  (StripW1p δ (chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate
      (A.branches b).splice.chart (A.branches b).left.component.tube
      (A.branches b).right.component.tube (A.branches b).inverse.left_alignment
      (A.branches b).inverse.right_alignment (A.branches b).splice.planes
      ((p.1 : Ici (A.source_data b).neck) : ℝ)) 4).subtypeL.comp
    ((((A.source_data b).gauges t₀).gauge (P.baseNb b t₀ J p)).sourceEquiv δ hδ 4).toContinuousLinearMap

theorem continuous_readerFamily : Continuous (fun a : ((A.source_data b).gauges t₀).neighborhood ↦
    (StripW1p δ (chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate
      (A.branches b).splice.chart (A.branches b).left.component.tube
      (A.branches b).right.component.tube (A.branches b).inverse.left_alignment
      (A.branches b).inverse.right_alignment (A.branches b).splice.planes
      ((a.val : Ici (A.source_data b).neck) : ℝ)) 4).subtypeL.comp
    ((((A.source_data b).gauges t₀).gauge a).sourceEquiv δ hδ 4).toContinuousLinearMap) :=
  ((A.source_data b).gauges t₀).continuous_sourceEquiv_reader δ hδ 4

theorem continuous_baseReader : Continuous (P.baseReader b t₀ J) := by
  have h := (continuous_readerFamily (hδ := hδ) b t₀).comp (P.continuous_baseNb b t₀ J)
  exact h

theorem norm_baseG (p : ↥(P.baseSet b t₀ J)) (w : Source (A.branches b).inverse (t₀ : ℝ)) :
    ‖P.baseG b t₀ J p w‖ = ‖P.baseReader b t₀ J p w‖ := rfl

/-- The inverse readers. -/
def baseInv (p : ↥(P.baseSet b t₀ J)) : Lp Jet 4 μ →L[ℝ] Lp Jet 4 μ :=
  ((A.source_data b).gauges t₀).inverseAmbient 4 (P.baseNb b t₀ J p)

theorem continuous_baseInv : Continuous (P.baseInv b t₀ J) := by
  have h := (((A.source_data b).gauges t₀).continuous_ambient 4).2.comp (P.continuous_baseNb b t₀ J)
  exact h

theorem norm_baseG_symm_le (p : ↥(P.baseSet b t₀ J)) :
    ‖((P.baseG b t₀ J p).symm :
        Source (A.branches b).inverse ((p.1 : Ici (A.source_data b).neck) : ℝ) →L[ℝ]
          Source (A.branches b).inverse (t₀ : ℝ))‖ ≤ ‖P.baseInv b t₀ J p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have h := congrArg (fun T : Source (A.branches b).inverse ((p.1 : Ici _) : ℝ) →L[ℝ] Lp Jet 4 μ ↦ T v)
    (((A.source_data b).gauges t₀).sourceEquiv_inverseAmbient (P.baseNb b t₀ J p) δ hδ 4)
  calc ‖((P.baseG b t₀ J p).symm : _ →L[ℝ] Source (A.branches b).inverse (t₀ : ℝ)) v‖
      = ‖(((P.baseG b t₀ J p).symm v : Source (A.branches b).inverse (t₀ : ℝ)) :
          Lp Jet 4 μ)‖ := rfl
    _ = ‖P.baseInv b t₀ J p ((v : Source (A.branches b).inverse ((p.1 : Ici _) : ℝ)) :
          Lp Jet 4 μ)‖ := congrArg norm h
    _ ≤ ‖P.baseInv b t₀ J p‖ *
        ‖((v : Source (A.branches b).inverse ((p.1 : Ici _) : ℝ)) : Lp Jet 4 μ)‖ :=
      (P.baseInv b t₀ J p).le_opNorm _
    _ = ‖P.baseInv b t₀ J p‖ * ‖v‖ := rfl

theorem baseSet_neck (p : ↥(P.baseSet b t₀ J)) : P.neck ≤ ((p.1 : Ici (A.source_data b).neck) : ℝ) :=
  p.2.1

theorem baseSet_original (p : ↥(P.baseSet b t₀ J)) :
    A.neck ≤ ((p.1 : Ici (A.source_data b).neck) : ℝ) :=
  P.original_neck_le.trans p.2.1

/-- The two phase functionals at the neck of `p`. -/
def baseLeft (p : ↥(P.baseSet b t₀ J)) :
    Source (A.branches b).inverse ((p.1 : Ici (A.source_data b).neck) : ℝ) →L[ℝ] ℝ :=
  (Csl b).left.test.sourceFunctional hδ ((p.1 : Ici (A.source_data b).neck) : ℝ)
    (A.branches b).inverse.left_alignment

def baseRight (p : ↥(P.baseSet b t₀ J)) :
    Source (A.branches b).inverse ((p.1 : Ici (A.source_data b).neck) : ℝ) →L[ℝ] ℝ :=
  (Csl b).right.test.sourceFunctional hδ (-((p.1 : Ici (A.source_data b).neck) : ℝ))
    (A.branches b).inverse.right_alignment

/-- The pulled-back slice functionals (two phases). -/
def baseLambda (p : ↥(P.baseSet b t₀ J)) : Source (A.branches b).inverse (t₀ : ℝ) →L[ℝ] ℝ × ℝ :=
  ((P.baseLeft b t₀ J p).comp (P.baseG b t₀ J p).toContinuousLinearMap).prod
    ((P.baseRight b t₀ J p).comp (P.baseG b t₀ J p).toContinuousLinearMap)

theorem continuous_baseLambda (h₀ : P.neck ≤ (t₀ : ℝ)) : Continuous (P.baseLambda b t₀ J) := by
  have hneck : (Csl b).neck ≤ (t₀ : ℝ) := (P.slice_neck_le b).trans h₀
  have hl := ((Csl b).left_dual_continuous t₀ hneck).comp (P.continuous_baseNb b t₀ J)
  have hr := ((Csl b).right_dual_continuous t₀ hneck).comp (P.continuous_baseNb b t₀ J)
  have h := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hl.prodMk hr)
  exact h

theorem baseLambda_apply (p : ↥(P.baseSet b t₀ J)) (w : Source (A.branches b).inverse (t₀ : ℝ)) :
    P.baseLambda b t₀ J p w =
      (P.baseLeft b t₀ J p (P.baseG b t₀ J p w), P.baseRight b t₀ J p (P.baseG b t₀ J p w)) := rfl

theorem mem_twoPhaseSlice_iff (p : ↥(P.baseSet b t₀ J))
    (v : Source (A.branches b).inverse ((p.1 : Ici (A.source_data b).neck) : ℝ)) :
    v ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ((p.1 : Ici (A.source_data b).neck) : ℝ) ↔
      P.baseLeft b t₀ J p v = 0 ∧ P.baseRight b t₀ J p v = 0 :=
  ⟨fun hm ↦ ⟨LinearMap.mem_ker.mp (Submodule.mem_inf.mp hm).1,
    LinearMap.mem_ker.mp (Submodule.mem_inf.mp hm).2⟩,
   fun h ↦ Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr h.1, LinearMap.mem_ker.mpr h.2⟩⟩

theorem baseLambda_symm_right_inverse (p : ↥(P.baseSet b t₀ J)) (y : Y) :
    P.baseLambda b t₀ J p ((P.baseG b t₀ J p).symm
      (P.right_inverse b _ (P.baseSet_neck b t₀ J p) y)) = 0 := by
  have hm := (P.mem_twoPhaseSlice_iff b t₀ J p _).mp
    (P.right_inverse_mem_slice b _ (P.baseSet_neck b t₀ J p) y)
  have h1 := P.baseLambda_apply b t₀ J p ((P.baseG b t₀ J p).symm
    (P.right_inverse b _ (P.baseSet_neck b t₀ J p) y))
  have h2 : P.baseG b t₀ J p ((P.baseG b t₀ J p).symm
      (P.right_inverse b _ (P.baseSet_neck b t₀ J p) y)) =
      P.right_inverse b _ (P.baseSet_neck b t₀ J p) y :=
    (P.baseG b t₀ J p).apply_symm_apply _
  refine h1.trans (Prod.ext ?_ ?_)
  · exact (congrArg (fun v ↦ P.baseLeft b t₀ J p v) h2).trans hm.1
  · exact (congrArg (fun v ↦ P.baseRight b t₀ J p v) h2).trans hm.2

theorem baseG_mem_range (p : ↥(P.baseSet b t₀ J)) (w : Source (A.branches b).inverse (t₀ : ℝ))
    (hw : P.baseLambda b t₀ J p w = 0) :
    P.baseG b t₀ J p w ∈ (P.right_inverse b _ (P.baseSet_neck b t₀ J p)).range := by
  have hw' := (P.baseLambda_apply b t₀ J p w).symm.trans hw
  have hm := (P.mem_twoPhaseSlice_iff b t₀ J p (P.baseG b t₀ J p w)).mpr
    ⟨congrArg Prod.fst hw', congrArg Prod.snd hw'⟩
  exact (P.inverse_range b _ (P.baseSet_neck b t₀ J p)).symm.le hm

theorem baseIndependent (p : ↥(P.baseSet b t₀ J)) :
    LinearIndependent ℝ ![P.baseLeft b t₀ J p, P.baseRight b t₀ J p] :=
  ((Csl b).independent ((p.1 : Ici (A.source_data b).neck) : ℝ)
      ((P.slice_neck_le b).trans p.2.1)).1

theorem baseProd_surjective (p : ↥(P.baseSet b t₀ J)) :
    Function.Surjective ((P.baseLeft b t₀ J p).prod (P.baseRight b t₀ J p)) :=
  surjective_prod_of_linearIndependent _ _ (P.baseIndependent b t₀ J p)

theorem baseLambda_surjective (p : ↥(P.baseSet b t₀ J)) :
    Function.Surjective (P.baseLambda b t₀ J p) := by
  intro y
  refine (P.baseProd_surjective b t₀ J p y).elim fun u hu ↦ ⟨(P.baseG b t₀ J p).symm u, ?_⟩
  have h2 : P.baseG b t₀ J p ((P.baseG b t₀ J p).symm u) = u :=
    (P.baseG b t₀ J p).apply_symm_apply u
  have hu' : (P.baseLeft b t₀ J p u, P.baseRight b t₀ J p u) = y := hu
  exact (P.baseLambda_apply b t₀ J p _).trans
    ((congrArg (fun v ↦ (P.baseLeft b t₀ J p v, P.baseRight b t₀ J p v)) h2).trans hu')

/-- The selected zero, section, derivative and slice inverse at the neck of `p`. -/
def baseZero (p : ↥(P.baseSet b t₀ J)) :
    Source (A.branches b).inverse ((p.1 : Ici (A.source_data b).neck) : ℝ) :=
  P.correction b _ (P.baseSet_neck b t₀ J p)

def baseSection (p : ↥(P.baseSet b t₀ J)) :
    Source (A.branches b).inverse ((p.1 : Ici (A.source_data b).neck) : ℝ) → Y :=
  offsetSection (A.branches b).inverse (originalPacket A b _ (P.baseSet_original b t₀ J p))
    (originalOffset A b _ (P.baseSet_original b t₀ J p))

def baseDeriv (p : ↥(P.baseSet b t₀ J)) :
    Source (A.branches b).inverse ((p.1 : Ici (A.source_data b).neck) : ℝ) →L[ℝ] Y :=
  centreDerivative (A.branches b).inverse (originalPacket A b _ (P.baseSet_original b t₀ J p))

def baseQ (p : ↥(P.baseSet b t₀ J)) :
    Y →L[ℝ] Source (A.branches b).inverse ((p.1 : Ici (A.source_data b).neck) : ℝ) :=
  P.right_inverse b _ (P.baseSet_neck b t₀ J p)

theorem baseQ_spec (p : ↥(P.baseSet b t₀ J)) :
    (P.baseDeriv b t₀ J p).comp (P.baseQ b t₀ J p) = ContinuousLinearMap.id ℝ Y :=
  P.inverse_eq b _ (P.baseSet_neck b t₀ J p)

theorem baseQ_norm (p : ↥(P.baseSet b t₀ J)) : ‖P.baseQ b t₀ J p‖ ≤ P.bound :=
  P.inverse_norm b _ (P.baseSet_neck b t₀ J p)

theorem baseZero_spec (p : ↥(P.baseSet b t₀ J)) :
    P.baseZero b t₀ J p ∈ closedBall (0 : Source (A.branches b).inverse
        ((p.1 : Ici (A.source_data b).neck) : ℝ)) (P.newtonRadius b) ∧
      P.baseZero b t₀ J p ∈ (P.baseQ b t₀ J p).range ∧
      P.baseSection b t₀ J p (P.baseZero b t₀ J p) = 0 :=
  ⟨closedBall_subset_closedBall (P.radius_lt_newtonRadius b).le
      (P.correction_mem b _ (P.baseSet_neck b t₀ J p)),
    P.correction_range b _ (P.baseSet_neck b t₀ J p),
    P.equation_zero b _ (P.baseSet_neck b t₀ J p)⟩

theorem baseQuadratic (p : ↥(P.baseSet b t₀ J)) :
    ∀ u ∈ closedBall (0 : Source (A.branches b).inverse
        ((p.1 : Ici (A.source_data b).neck) : ℝ)) (P.newtonRadius b),
    ∀ v ∈ closedBall (0 : Source (A.branches b).inverse
        ((p.1 : Ici (A.source_data b).neck) : ℝ)) (P.newtonRadius b),
      ‖remainder (P.baseSection b t₀ J p) (P.baseDeriv b t₀ J p) u -
        remainder (P.baseSection b t₀ J p) (P.baseDeriv b t₀ J p) v‖ ≤
        P.newtonConstant b * (‖u‖ + ‖v‖) * ‖u - v‖ :=
  P.quadratic b _ (P.baseSet_neck b t₀ J p)

/-- The base point. -/
def basePoint (h₀ : P.neck ≤ (t₀ : ℝ))
    (hJ : (⟨t₀, ((A.source_data b).gauges t₀).base_mem⟩ :
      ((A.source_data b).gauges t₀).neighborhood) ∈ J) : ↥(P.baseSet b t₀ J) :=
  ⟨t₀, h₀, ((A.source_data b).gauges t₀).base_mem, hJ⟩

theorem baseG_basePoint_symm (h₀ : P.neck ≤ (t₀ : ℝ))
    (hJ : (⟨t₀, ((A.source_data b).gauges t₀).base_mem⟩ :
      ((A.source_data b).gauges t₀).neighborhood) ∈ J)
    (v : Source (A.branches b).inverse (t₀ : ℝ)) :
    (P.baseG b t₀ J (P.basePoint b t₀ J h₀ hJ)).symm v = v := by
  have hbase : P.baseG b t₀ J (P.basePoint b t₀ J h₀ hJ) =
      ContinuousLinearEquiv.refl ℝ (Source (A.branches b).inverse (t₀ : ℝ)) :=
    ((A.source_data b).gauges t₀).sourceEquiv_base δ hδ 4
  have h1 := congrArg (fun e : Source (A.branches b).inverse (t₀ : ℝ) ≃L[ℝ]
    Source (A.branches b).inverse (t₀ : ℝ) ↦ e.symm v) hbase
  exact h1

theorem isOpen_baseVicinity (hJ : IsOpen J) :
    IsOpen {t : Ici (A.source_data b).neck | ∃ h : t ∈ ((A.source_data b).gauges t₀).neighborhood,
      (⟨t, h⟩ : ((A.source_data b).gauges t₀).neighborhood) ∈ J} := by
  have hV : {t : Ici (A.source_data b).neck | ∃ h : t ∈ ((A.source_data b).gauges t₀).neighborhood,
      (⟨t, h⟩ : ((A.source_data b).gauges t₀).neighborhood) ∈ J} = Subtype.val '' J := by
    ext t
    constructor
    · rintro ⟨h, hj⟩
      exact ⟨⟨t, h⟩, hj, rfl⟩
    · rintro ⟨⟨t', h'⟩, hj, rfl⟩
      exact ⟨h', hj⟩
  rw [hV]
  exact ((A.source_data b).gauges t₀).isOpen_neighborhood.isOpenMap_subtype_val J hJ

variable (hPackets : ∀ c ∈ J,
  Nonempty (Packet (A.branches b).inverse ((c.val : Ici (A.source_data b).neck) : ℝ)))

/-- Packets on `J`: the original packets, and below the original neck any packet. -/
def basePacket (j : ↥J) : Packet (A.branches b).inverse
    (((j.val : ((A.source_data b).gauges t₀).neighborhood).val : Ici (A.source_data b).neck) : ℝ) :=
  if h : A.neck ≤
      (((j.val : ((A.source_data b).gauges t₀).neighborhood).val :
        Ici (A.source_data b).neck) : ℝ) then
    originalPacket A b _ h
  else Classical.choice (hPackets j.val j.property)

/-- Offsets on `J`: the original offsets, and below the original neck that of the packet. -/
def baseOffset (j : ↥J) : Y :=
  if h : A.neck ≤
      (((j.val : ((A.source_data b).gauges t₀).neighborhood).val :
        Ici (A.source_data b).neck) : ℝ) then
    originalOffset A b _ h
  else Classical.choose (exists_originalOffset_of_packet (A.branches b).inverse _
    (basePacket b t₀ J hPackets j))

theorem basePacket_eq (j : ↥J) (h : A.neck ≤
      (((j.val : ((A.source_data b).gauges t₀).neighborhood).val :
        Ici (A.source_data b).neck) : ℝ)) :
    basePacket b t₀ J hPackets j = originalPacket A b _ h :=
  dite_eq_left h

theorem baseOffset_eq (j : ↥J) (h : A.neck ≤
      (((j.val : ((A.source_data b).gauges t₀).neighborhood).val :
        Ici (A.source_data b).neck) : ℝ)) :
    baseOffset b t₀ J hPackets j = originalOffset A b _ h :=
  dite_eq_left h

theorem baseOffset_isOriginal (j : ↥J) :
    IsOriginalOffset (A.branches b).inverse
      (((j.val : ((A.source_data b).gauges t₀).neighborhood).val :
        Ici (A.source_data b).neck) : ℝ) (baseOffset b t₀ J hPackets j) := by
  by_cases h : A.neck ≤
      (((j.val : ((A.source_data b).gauges t₀).neighborhood).val :
        Ici (A.source_data b).neck) : ℝ)
  · have h1 := baseOffset_eq b t₀ J hPackets j h
    exact Eq.mpr (congrArg (IsOriginalOffset (A.branches b).inverse _) h1)
      (originalOffset_isOriginal A b _ h)
  · have h1 : baseOffset b t₀ J hPackets j = Classical.choose
        (exists_originalOffset_of_packet (A.branches b).inverse _ (basePacket b t₀ J hPackets j)) :=
      dite_eq_right h
    exact Eq.mpr (congrArg (IsOriginalOffset (A.branches b).inverse _) h1)
      (Classical.choose_spec
        (exists_originalOffset_of_packet (A.branches b).inverse _ (basePacket b t₀ J hPackets j)))

/-- The map into the parameter space of the equation continuity. -/
def basePhi (q : ↥(P.baseSet b t₀ J) × Source (A.branches b).inverse (t₀ : ℝ)) :
    ↥J × Source (A.branches b).inverse (t₀ : ℝ) :=
  (⟨P.baseNb b t₀ J q.1, q.1.2.2.snd⟩, q.2)

theorem continuous_basePhi : Continuous (P.basePhi b t₀ J) := by
  have h1 := ((P.continuous_baseNb b t₀ J).comp continuous_fst).subtype_mk
    (p := fun c ↦ c ∈ J) (fun q : ↥(P.baseSet b t₀ J) × Source (A.branches b).inverse (t₀ : ℝ) ↦
      q.1.2.2.snd)
  have h2 := h1.prodMk continuous_snd
  exact h2

/-- The pulled-back restored equation of the equation continuity. -/
def baseRestored (r : ↥J × Source (A.branches b).inverse (t₀ : ℝ)) : Y :=
  JainFirst.Pairwise.NativeTrineRestoredEquation.restoredEquation (A.source_data b) hδ t₀
    r.1.val (basePacket b t₀ J hPackets r.1) (baseOffset b t₀ J hPackets r.1) r.2

theorem baseSection_eq (q : ↥(P.baseSet b t₀ J) × Source (A.branches b).inverse (t₀ : ℝ)) :
    P.baseSection b t₀ J q.1 (P.baseG b t₀ J q.1 q.2) =
      baseRestored (hδ := hδ) b t₀ J hPackets (P.basePhi b t₀ J q) := by
  have hq : A.neck ≤ ((((P.basePhi b t₀ J q).1.val : ((A.source_data b).gauges t₀).neighborhood).val :
      Ici (A.source_data b).neck) : ℝ) := P.baseSet_original b t₀ J q.1
  have hC := basePacket_eq b t₀ J hPackets (P.basePhi b t₀ J q).1 hq
  have hE := baseOffset_eq b t₀ J hPackets (P.basePhi b t₀ J q).1 hq
  have e1 : baseRestored (hδ := hδ) b t₀ J hPackets (P.basePhi b t₀ J q) =
      offsetSection (A.branches b).inverse (basePacket b t₀ J hPackets (P.basePhi b t₀ J q).1)
        (baseOffset b t₀ J hPackets (P.basePhi b t₀ J q).1)
        ((A.source_data b).sourceEquiv hδ t₀ (P.basePhi b t₀ J q).1.val q.2) := rfl
  have e2 := congrArg₂ (fun (Z : Packet (A.branches b).inverse
      ((((P.basePhi b t₀ J q).1.val : ((A.source_data b).gauges t₀).neighborhood).val :
        Ici (A.source_data b).neck) : ℝ)) (e : Y) ↦
      offsetSection (A.branches b).inverse Z e
        ((A.source_data b).sourceEquiv hδ t₀ (P.basePhi b t₀ J q).1.val q.2)) hC hE
  have e3 : P.baseSection b t₀ J q.1 (P.baseG b t₀ J q.1 q.2) =
      offsetSection (A.branches b).inverse (originalPacket A b _ hq) (originalOffset A b _ hq)
        ((A.source_data b).sourceEquiv hδ t₀ (P.basePhi b t₀ J q).1.val q.2) := rfl
  exact e3.trans (e2.symm.trans e1.symm)

theorem norm_base_symm_zero_lt (h₀ : P.neck ≤ (t₀ : ℝ))
    (hJ : (⟨t₀, ((A.source_data b).gauges t₀).base_mem⟩ :
      ((A.source_data b).gauges t₀).neighborhood) ∈ J) {ρE : ℝ} (hρE : P.radius < ρE) :
    ‖(P.baseG b t₀ J (P.basePoint b t₀ J h₀ hJ)).symm
      (P.baseZero b t₀ J (P.basePoint b t₀ J h₀ hJ))‖ < ρE := by
  have h1 := P.baseG_basePoint_symm b t₀ J h₀ hJ (P.baseZero b t₀ J (P.basePoint b t₀ J h₀ hJ))
  have h2 : ‖P.baseZero b t₀ J (P.basePoint b t₀ J h₀ hJ)‖ ≤ P.radius :=
    mem_closedBall_zero_iff.mp (P.correction_mem b _ _)
  exact (congrArg norm h1).trans_lt (h2.trans_lt hρE)

include hPackets in
theorem base_equation_continuousAt (h₀ : P.neck ≤ (t₀ : ℝ))
    (hJ : (⟨t₀, ((A.source_data b).gauges t₀).base_mem⟩ :
      ((A.source_data b).gauges t₀).neighborhood) ∈ J) {ρE : ℝ} (hρE : P.radius < ρE)
    (hCont : ∀ (C : ∀ c : ↥J, Packet (A.branches b).inverse
        (((c.val : ((A.source_data b).gauges t₀).neighborhood).val :
          Ici (A.source_data b).neck) : ℝ)) (e : ↥J → Y),
      (∀ c : ↥J, IsOriginalOffset (A.branches b).inverse
        (((c.val : ((A.source_data b).gauges t₀).neighborhood).val :
          Ici (A.source_data b).neck) : ℝ) (e c)) →
      ContinuousOn (fun r : ↥J × Source (A.branches b).inverse (t₀ : ℝ) ↦
        JainFirst.Pairwise.NativeTrineRestoredEquation.restoredEquation (A.source_data b) hδ t₀
          r.1.val (C r.1) (e r.1) r.2) (univ ×ˢ closedBall 0 ρE)) :
    ContinuousAt (fun q : ↥(P.baseSet b t₀ J) × Source (A.branches b).inverse (t₀ : ℝ) ↦
        P.baseSection b t₀ J q.1 (P.baseG b t₀ J q.1 q.2))
      (P.basePoint b t₀ J h₀ hJ, (P.baseG b t₀ J (P.basePoint b t₀ J h₀ hJ)).symm
        (P.baseZero b t₀ J (P.basePoint b t₀ J h₀ hJ))) := by
  have hw₀ := P.norm_base_symm_zero_lt b t₀ J h₀ hJ hρE
  have hnhds : univ ×ˢ closedBall (0 : Source (A.branches b).inverse (t₀ : ℝ)) ρE ∈
      𝓝 (P.basePhi b t₀ J (P.basePoint b t₀ J h₀ hJ, (P.baseG b t₀ J (P.basePoint b t₀ J h₀ hJ)).symm
        (P.baseZero b t₀ J (P.basePoint b t₀ J h₀ hJ)))) :=
    prod_mem_nhds univ_mem (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hw₀))
  have hR := (hCont (basePacket b t₀ J hPackets) (baseOffset b t₀ J hPackets)
    (baseOffset_isOriginal b t₀ J hPackets)).continuousAt hnhds
  have hR' : ContinuousAt (baseRestored (hδ := hδ) b t₀ J hPackets)
      (P.basePhi b t₀ J (P.basePoint b t₀ J h₀ hJ, (P.baseG b t₀ J (P.basePoint b t₀ J h₀ hJ)).symm
        (P.baseZero b t₀ J (P.basePoint b t₀ J h₀ hJ)))) := hR
  have hc := hR'.comp (P.continuous_basePhi b t₀ J).continuousAt
  exact hc.congr (Eventually.of_forall fun q ↦ (P.baseSection_eq b t₀ J hPackets q).symm)

include hPackets in
theorem base_carried_continuousAt (h₀ : P.neck ≤ (t₀ : ℝ))
    (hJ : (⟨t₀, ((A.source_data b).gauges t₀).base_mem⟩ :
      ((A.source_data b).gauges t₀).neighborhood) ∈ J) {ρE : ℝ} (hρE : P.radius < ρE)
    (hCont : ∀ (C : ∀ c : ↥J, Packet (A.branches b).inverse
        (((c.val : ((A.source_data b).gauges t₀).neighborhood).val :
          Ici (A.source_data b).neck) : ℝ)) (e : ↥J → Y),
      (∀ c : ↥J, IsOriginalOffset (A.branches b).inverse
        (((c.val : ((A.source_data b).gauges t₀).neighborhood).val :
          Ici (A.source_data b).neck) : ℝ) (e c)) →
      ContinuousOn (fun r : ↥J × Source (A.branches b).inverse (t₀ : ℝ) ↦
        JainFirst.Pairwise.NativeTrineRestoredEquation.restoredEquation (A.source_data b) hδ t₀
          r.1.val (C r.1) (e r.1) r.2) (univ ×ˢ closedBall 0 ρE)) :
    ContinuousAt (fun p : ↥(P.baseSet b t₀ J) ↦ (P.baseG b t₀ J p).symm (P.baseZero b t₀ J p))
      (P.basePoint b t₀ J h₀ hJ) := by
  have hinv : ∀ᶠ p in 𝓝 (P.basePoint b t₀ J h₀ hJ),
      ‖((P.baseG b t₀ J p).symm : Source (A.branches b).inverse
        ((p.1 : Ici (A.source_data b).neck) : ℝ) →L[ℝ] Source (A.branches b).inverse (t₀ : ℝ))‖ ≤
        ‖P.baseInv b t₀ J (P.basePoint b t₀ J h₀ hJ)‖ + 1 := by
    have hc := (P.continuous_baseInv b t₀ J).norm.continuousAt (x := P.basePoint b t₀ J h₀ hJ)
    filter_upwards [hc.eventually (gt_mem_nhds
      (lt_add_one ‖P.baseInv b t₀ J (P.basePoint b t₀ J h₀ hJ)‖))] with p hp
    exact (P.norm_baseG_symm_le b t₀ J p).trans hp.le
  have hx₀ : ‖P.baseZero b t₀ J (P.basePoint b t₀ J h₀ hJ)‖ < P.newtonRadius b :=
    (mem_closedBall_zero_iff.mp (P.correction_mem b _ _)).trans_lt (P.radius_lt_newtonRadius b)
  have hf := P.base_equation_continuousAt b t₀ J hPackets h₀ hJ hρE hCont
  exact continuousAt_symm_sliceZero
    (E := fun p : ↥(P.baseSet b t₀ J) ↦
      Source (A.branches b).inverse ((p.1 : Ici (A.source_data b).neck) : ℝ))
    (P.baseG b t₀ J) (P.baseReader b t₀ J) (P.norm_baseG b t₀ J)
    (P.continuous_baseReader b t₀ J).continuousAt hinv
    (P.baseSection b t₀ J) (P.baseDeriv b t₀ J) (P.baseQ b t₀ J) (P.baseLambda b t₀ J)
    P.bound_pos.le (P.newtonConstant_nonneg b) (P.baseQ_spec b t₀ J) (P.baseQ_norm b t₀ J)
    (P.baseQuadratic b t₀ J) (P.newton_small b) (P.baseLambda_symm_right_inverse b t₀ J)
    (P.baseG_mem_range b t₀ J) (P.continuous_baseLambda b t₀ J h₀).continuousAt
    (P.baseLambda_surjective b t₀ J _) (P.baseZero b t₀ J) (P.baseZero_spec b t₀ J) hx₀ hf

theorem ambientZero_eq_forward (p : ↥(P.baseSet b t₀ J)) :
    P.ambientZero b p.1 = ((A.source_data b).gauges t₀).forwardAmbient 4 (P.baseNb b t₀ J p)
      (((P.baseG b t₀ J p).symm (P.baseZero b t₀ J p) :
        Source (A.branches b).inverse (t₀ : ℝ)) : Lp Jet 4 μ) := by
  have h1 := P.ambientZero_of_le b p.1 (P.baseSet_neck b t₀ J p)
  have h2 := congrArg (fun T : Source (A.branches b).inverse (t₀ : ℝ) →L[ℝ] Lp Jet 4 μ ↦
      T ((P.baseG b t₀ J p).symm (P.baseZero b t₀ J p)))
    (((A.source_data b).gauges t₀).sourceEquiv_forwardAmbient (P.baseNb b t₀ J p) δ hδ 4)
  have h3 : ((P.baseG b t₀ J p ((P.baseG b t₀ J p).symm (P.baseZero b t₀ J p)) :
        Source (A.branches b).inverse ((p.1 : Ici (A.source_data b).neck) : ℝ)) : Lp Jet 4 μ) =
      ((P.baseZero b t₀ J p :
        Source (A.branches b).inverse ((p.1 : Ici (A.source_data b).neck) : ℝ)) : Lp Jet 4 μ) :=
    congrArg Subtype.val ((P.baseG b t₀ J p).apply_symm_apply _)
  exact h1.trans (h3.symm.trans h2)

end BaseNeck

/-- At every base neck of the ray, the ambient readout of the zeros of member `b` is continuous within
the ray. -/
theorem continuousWithinAt_ambientZero {ρE : ℝ} (hρE : P.radius < ρE)
    (b : TrineHeightBrokenConfigurations D) (t₀ : Ici (A.source_data b).neck)
    (h₀ : P.neck ≤ (t₀ : ℝ))
    (hLoc : JainFirst.Pairwise.NativeTrineRestoredEquation.LocalEquationContinuity
      (A.source_data b) hδ ρE t₀) :
    ContinuousWithinAt (P.ambientZero b) {t | P.neck ≤ (t : ℝ)} t₀ := by
  refine Exists.elim hLoc fun J hJ ↦ ?_
  have hp := P.base_carried_continuousAt b t₀ J hJ.2.2.1 h₀ hJ.2.1 hρE hJ.2.2.2.2
  have h1 : ContinuousAt (fun p : ↥(P.baseSet b t₀ J) ↦
      ((A.source_data b).gauges t₀).forwardAmbient 4 (P.baseNb b t₀ J p)
        (((P.baseG b t₀ J p).symm (P.baseZero b t₀ J p) :
          Source (A.branches b).inverse (t₀ : ℝ)) : Lp Jet 4 μ))
      (P.basePoint b t₀ J h₀ hJ.2.1) := by
    have hfw := ((((A.source_data b).gauges t₀).continuous_ambient 4).1.comp
      (P.continuous_baseNb b t₀ J)).continuousAt (x := P.basePoint b t₀ J h₀ hJ.2.1)
    have hv := continuous_subtype_val.continuousAt.comp hp
    have h := hfw.clm_apply hv
    exact h
  have h2 : ContinuousAt ((P.baseSet b t₀ J).domRestrict (P.ambientZero b))
      (P.basePoint b t₀ J h₀ hJ.2.1) :=
    h1.congr (Eventually.of_forall fun p ↦ (P.ambientZero_eq_forward b t₀ J p).symm)
  have h3 : ContinuousWithinAt (P.ambientZero b) (P.baseSet b t₀ J) t₀ :=
    (continuousWithinAt_iff_continuousAt_domRestrict _ (P.basePoint b t₀ J h₀ hJ.2.1).2).mpr h2
  have hV := (isOpen_baseVicinity b t₀ J hJ.1).mem_nhds
    (show t₀ ∈ {t : Ici (A.source_data b).neck | ∃ h : t ∈ ((A.source_data b).gauges t₀).neighborhood,
      (⟨t, h⟩ : ((A.source_data b).gauges t₀).neighborhood) ∈ J} from ⟨_, hJ.2.1⟩)
  exact (continuousWithinAt_inter hV).mp h3

/-- The ambient readout of the zeros of member `b` is continuous on the ray. -/
theorem continuousOn_ambientZero {ρE : ℝ} (hρE : P.radius < ρE)
    (hLocal : ∀ (b : TrineHeightBrokenConfigurations D) (a : Ici (A.source_data b).neck),
      P.neck ≤ (a : ℝ) →
      JainFirst.Pairwise.NativeTrineRestoredEquation.LocalEquationContinuity
        (A.source_data b) hδ ρE a)
    (b : TrineHeightBrokenConfigurations D) :
    ContinuousOn (P.ambientZero b) {t | P.neck ≤ (t : ℝ)} :=
  fun t ht ↦ P.continuousWithinAt_ambientZero hρE b t ht (hLocal b t ht)

/-- The zeros carried to the fixed source of a base neck are continuous on its gauge neighbourhood. -/
theorem continuous_carried {ρE : ℝ} (hρE : P.radius < ρE)
    (hLocal : ∀ (b : TrineHeightBrokenConfigurations D) (a : Ici (A.source_data b).neck),
      P.neck ≤ (a : ℝ) →
      JainFirst.Pairwise.NativeTrineRestoredEquation.LocalEquationContinuity
        (A.source_data b) hδ ρE a)
    (b : TrineHeightBrokenConfigurations D) (a : Ici (A.source_data b).neck) :
    Continuous (fun ℓ : {ℓ : ((A.source_data b).gauges a).neighborhood //
        P.neck ≤ ((ℓ.1 : Ici (A.source_data b).neck) : ℝ)} ↦
      ((A.source_data b).sourceEquiv hδ a ℓ.1).symm
        (P.correction b ((ℓ.1 : Ici (A.source_data b).neck) : ℝ) ℓ.2)) := by
  have hR : Continuous (fun ℓ : {ℓ : ((A.source_data b).gauges a).neighborhood //
      P.neck ≤ ((ℓ.1 : Ici (A.source_data b).neck) : ℝ)} ↦ P.ambientZero b ℓ.1.1) := by
    have h := (P.continuousOn_ambientZero hρE hLocal b).comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val)
      (fun ℓ : {ℓ : ((A.source_data b).gauges a).neighborhood //
        P.neck ≤ ((ℓ.1 : Ici (A.source_data b).neck) : ℝ)} ↦ ℓ.2)
    exact h
  have hinv : Continuous (fun ℓ : {ℓ : ((A.source_data b).gauges a).neighborhood //
      P.neck ≤ ((ℓ.1 : Ici (A.source_data b).neck) : ℝ)} ↦
        ((A.source_data b).gauges a).inverseAmbient 4 ℓ.1) := by
    have h := (((A.source_data b).gauges a).continuous_ambient 4).2.comp
      (continuous_subtype_val (p := fun ℓ : ((A.source_data b).gauges a).neighborhood ↦
        P.neck ≤ ((ℓ.1 : Ici (A.source_data b).neck) : ℝ)))
    exact h
  have hcomp := hinv.clm_apply hR
  refine continuous_induced_rng.2 (hcomp.congr fun ℓ ↦ ?_)
  have h1 := P.ambientZero_of_le b ℓ.1.1 ℓ.2
  have h2 := congrArg (fun T : Source (A.branches b).inverse
      ((ℓ.1.1 : Ici (A.source_data b).neck) : ℝ) →L[ℝ] Lp Jet 4 μ ↦
      T (P.correction b ((ℓ.1 : Ici (A.source_data b).neck) : ℝ) ℓ.2))
    (((A.source_data b).gauges a).sourceEquiv_inverseAmbient ℓ.1 δ hδ 4)
  exact (congrArg (((A.source_data b).gauges a).inverseAmbient 4 ℓ.1) h1).trans h2.symm

end TrineCoherentPreFamily

end JainFirst.Unconditional.TrineCoherentCorrections
