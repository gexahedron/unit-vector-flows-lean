module

public import JainFirst.Pairwise.NativeCoherentBrokenCollar
public import JainFirst.Pairwise.NativeCoherentGluingLocalFullnessTrine
public import JainFirst.Unconditional.TrineCoherentCorrections.Main
import all JainFirst.Floer.StripTopologyCore

/-!
# Punctured collars of the same coherent local-S family

We keep the selected local datum, positive weight, original before-datum
index cap, and one coherent family `C`. The original packet supplies
finiteness of the complete broken carrier. The regional projection of
that very `C` supplies a common nonstationarity neck and, from its original
class addition, a common exact-energy neck. Continuity and injectivity of
its original quotient map then give actual native local fullness.

At one common positive later neck the reciprocal parametrization is a
homeomorphism onto an open subset of each original translation quotient.
Its native representative is literally the same original restored-offset
map. We do not reuse an earlier pointwise correction family, select a new
weight, or infer the original index cap from positivity alone.

This is the punctured-collar construction. Sequence coverage, convergence
of full native buildings, collar overlap coherence, and the original
Sobolev realization remain separate obligations.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeTrineCoherentCollar

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
open JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.TrineCoherentCorrections

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance trineCoherentCollarExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}

/-- Punctured collars on the complete original carrier, at one positive
neck. The chart range is the exact original native quotient ray of `C`.
The original signed classes and exact energies are retained on that ray. -/
structure CollarFamily (C : TrineCoherentCorrectionFamily A hδ Csl) (hδ' : 0 < δ) where
  neck : ℝ
  neck_pos : 0 < neck
  original_neck_le : C.neck ≤ neck
  nonstationary : ∀ (b : TrineHeightBrokenConfigurations D) (r : Ioi neck),
    ((C.regionalZero b r.val (original_neck_le.trans r.property.le)).nativeStrip hδ').Nonstationary
  open_image : ∀ b : TrineHeightBrokenConfigurations D,
    IsOpen (range (C.localFullnessQuotient hδ' b original_neck_le (nonstationary b)))
  chart : ∀ b : TrineHeightBrokenConfigurations D,
    Ioo (0 : ℝ) (1 / neck) ≃ₜ
      range (C.localFullnessQuotient hδ' b original_neck_le (nonstationary b))
  chart_eq : ∀ (b : TrineHeightBrokenConfigurations D) (t : Ioo (0 : ℝ) (1 / neck)),
    (chart b t).val = C.localFullnessQuotient hδ' b original_neck_le (nonstationary b)
      (reciprocalNeckHomeomorph neck_pos t)
  class_add : ∀ (b : TrineHeightBrokenConfigurations D) (r : Ioi neck),
    ((C.regionalZero b r.val (original_neck_le.trans r.property.le)).nativeStrip hδ').polygonClass =
      (A.branches b).left.representative.polygonClass +
        (A.branches b).right.representative.polygonClass
  energy_add : ∀ (b : TrineHeightBrokenConfigurations D) (r : Ioi neck),
    ((C.regionalZero b r.val (original_neck_le.trans r.property.le)).nativeStrip hδ').energy =
      b.2.2.2.1.val.energy + b.2.2.2.2.val.energy

namespace CollarFamily

variable {C : TrineCoherentCorrectionFamily A hδ Csl} {hδ' : 0 < δ}
  (K : CollarFamily C hδ')

/-- The native representative at collar parameter `t` is the regional
zero of `C` at the reciprocal neck, without another choice. -/
def nativeStrip (b : TrineHeightBrokenConfigurations D)
    (t : Ioo (0 : ℝ) (1 / K.neck)) : Strip D b.1 b.2.1 :=
  (C.regionalZero b (reciprocalNeckHomeomorph K.neck_pos t).val
    (K.original_neck_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le)).nativeStrip hδ'

/-- Literal equality on the entire original compactified strip. -/
theorem nativeStrip_map (b : TrineHeightBrokenConfigurations D)
    (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (K.nativeStrip b t).map =
      (originalPacket A b (reciprocalNeckHomeomorph K.neck_pos t).val
        (C.original_neck_le.trans
          (K.original_neck_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le))).tube.map
        (C.correction b (reciprocalNeckHomeomorph K.neck_pos t).val
          (K.original_neck_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le)) := rfl

theorem chart_eq_stripPoint (b : TrineHeightBrokenConfigurations D)
    (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (K.chart b t).val = stripPoint D b.1 b.2.1
      ⟨K.nativeStrip b t, K.nonstationary b (reciprocalNeckHomeomorph K.neck_pos t)⟩ :=
  K.chart_eq b t

theorem nativeStrip_class (b : TrineHeightBrokenConfigurations D)
    (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (K.nativeStrip b t).polygonClass = (A.branches b).left.representative.polygonClass +
      (A.branches b).right.representative.polygonClass :=
  K.class_add b (reciprocalNeckHomeomorph K.neck_pos t)

theorem nativeStrip_energy (b : TrineHeightBrokenConfigurations D)
    (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (K.nativeStrip b t).energy = b.2.2.2.1.val.energy + b.2.2.2.2.val.energy :=
  K.energy_add b (reciprocalNeckHomeomorph K.neck_pos t)

/-- Restrict this very family to an arbitrary later neck. Native maps,
classes, energies and the original quotient are unchanged, allowing the
local-S and ordinary collars to share the maximum of their necks. -/
def restrict (N : ℝ) (hN : K.neck ≤ N) : CollarFamily C hδ' := by
  have hNpos : 0 < N := K.neck_pos.trans_le hN
  have hCN : C.neck ≤ N := K.original_neck_le.trans hN
  let includeRay (r : Ioi N) : Ioi K.neck := ⟨r.val, hN.trans_lt r.property⟩
  let hn (b : TrineHeightBrokenConfigurations D) (r : Ioi N) :
      ((C.regionalZero b r.val (hCN.trans r.property.le)).nativeStrip hδ').Nonstationary :=
    K.nonstationary b (includeRay r)
  have hOpen (b : TrineHeightBrokenConfigurations D) :
      IsOpenEmbedding (C.localFullnessQuotient hδ' b hCN (hn b)) :=
    isOpenEmbedding_restrictRay hN
      (C.localFullnessQuotient hδ' b K.original_neck_le (K.nonstationary b))
      (isOpenEmbedding_of_collar K.neck_pos
        (C.localFullnessQuotient hδ' b K.original_neck_le (K.nonstationary b))
        (K.open_image b) (K.chart b) (K.chart_eq b))
  exact {
    neck := N
    neck_pos := hNpos
    original_neck_le := hCN
    nonstationary := hn
    open_image := fun b ↦ (hOpen b).isOpen_range
    chart := fun b ↦ collarOfOpenEmbedding hNpos
      (C.localFullnessQuotient hδ' b hCN (hn b)) (hOpen b)
    chart_eq := fun b t ↦ collarOfOpenEmbedding_apply_coe hNpos
      (C.localFullnessQuotient hδ' b hCN (hn b)) (hOpen b) t
    class_add := fun b r ↦ K.class_add b (includeRay r)
    energy_add := fun b r ↦ K.energy_add b (includeRay r) }

@[simp] theorem restrict_neck (N : ℝ) (hN : K.neck ≤ N) :
    (K.restrict N hN).neck = N := rfl

def restrictParameter (N : ℝ) (hN : K.neck ≤ N) (t : Ioo (0 : ℝ) (1 / N)) :
    Ioo (0 : ℝ) (1 / K.neck) :=
  ⟨t.val, t.property.1,
    t.property.2.trans_le (one_div_le_one_div_of_le K.neck_pos hN)⟩

/-- The same original physical correction is retained on every smaller
punctured parameter interval. -/
theorem restrict_nativeStrip (N : ℝ) (hN : K.neck ≤ N)
    (b : TrineHeightBrokenConfigurations D) (t : Ioo (0 : ℝ) (1 / N)) :
    (K.restrict N hN).nativeStrip b t = K.nativeStrip b (K.restrictParameter N hN t) := rfl

theorem restrict_chart (N : ℝ) (hN : K.neck ≤ N)
    (b : TrineHeightBrokenConfigurations D) (t : Ioo (0 : ℝ) (1 / N)) :
    ((K.restrict N hN).chart b t).val = (K.chart b (K.restrictParameter N hN t)).val := by
  rw [(K.restrict N hN).chart_eq_stripPoint, K.chart_eq_stripPoint]
  rfl

end CollarFamily

/-- Construct all local-S punctured collars at one later positive neck.
The original packet derives complete-carrier finiteness; nonstationarity
and exact energy follow from the same regional zeros. The original native
index theorem is reapplied through local fullness using the retained cap
and class addition of the actual coherent recovery. No index witness or
collar openness is added as a new premise. -/
theorem exists_collarFamily
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    {F : TrineKleinHilbertHeightFamily ε} {a : HilbertParameters}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (hCap : δ < Classical.choose
      (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ))
    {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (C : TrineCoherentCorrectionFamily A hδ Csl) (hδ' : 0 < δ) (hRate : 0 < rate)
    (hMap : ∀ b : TrineHeightBrokenConfigurations (F.data a),
      Continuous (fun r : Ici C.neck ↦ (C.regionalZero b r.val r.property).physicalMap))
    (hInjective : ∃ T : ℝ, ∀ (b : TrineHeightBrokenConfigurations (F.data a))
      (R S : ℝ) (hR : C.neck ≤ R) (hS : C.neck ≤ S)
      (nR : ((C.regionalZero b R hR).nativeStrip hδ').Nonstationary)
      (nS : ((C.regionalZero b S hS).nativeStrip hδ').Nonstationary),
      T ≤ R → T ≤ S →
      stripPoint (F.data a) b.1 b.2.1 ⟨(C.regionalZero b R hR).nativeStrip hδ', nR⟩ =
        stripPoint (F.data a) b.1 b.2.1 ⟨(C.regionalZero b S hS).nativeStrip hδ', nS⟩ → R = S)
    (hClass : ∀ b : TrineHeightBrokenConfigurations (F.data a),
      ∀ᶠ R : ℝ in atTop, ∀ hR : C.neck ≤ R,
        ((C.regionalZero b R hR).nativeStrip hδ').polygonClass =
          (A.branches b).left.representative.polygonClass +
            (A.branches b).right.representative.polygonClass) :
    Nonempty (CollarFamily C hδ') := by
  letI : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket
  obtain ⟨N₀, hN₀, hNon⟩ := (C.toRegionalFamily hRate).exists_nonstationaryNeck hδ'
  obtain ⟨N₁, _hN₁, hEnergy⟩ := (C.toRegionalFamily hRate).exists_energyNeck_of_class
    hδ' ε hε hπ (F.height a) hClass
  obtain ⟨T, hInjective⟩ := hInjective
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (eventually_all.2 hClass)
  let N := max N₀ (max N₁ (max T (max T₂ 1)))
  have hN₀N : N₀ ≤ N := le_max_left _ _
  have hN₁N : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hTN : T ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT₂N : T₂ ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hNpos : 0 < N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hCN : C.neck ≤ N := hN₀.trans hN₀N
  let hn (b : TrineHeightBrokenConfigurations (F.data a)) (r : Ioi N) :
      ((C.regionalZero b r.val (hCN.trans r.property.le)).nativeStrip hδ').Nonstationary :=
    hNon b r.val (hN₀N.trans r.property.le)
  have hOpen (b : TrineHeightBrokenConfigurations (F.data a)) :
      IsOpenEmbedding (C.localFullnessQuotient hδ' b hCN (hn b)) := by
    have hMapN : Continuous (fun r : Ioi N ↦
        (C.regionalZero b r.val (hCN.trans r.property.le)).physicalMap) :=
      (hMap b).comp
        (continuous_subtype_val.subtype_mk (fun r : Ioi N ↦ hCN.trans r.property.le))
    have hInjN : Injective (C.localFullnessQuotient hδ' b hCN (hn b)) := by
      intro r s hrs
      exact Subtype.ext (hInjective b r.val s.val _ _ (hn b r) (hn b s)
        (hTN.trans r.property.le) (hTN.trans s.property.le) hrs)
    refine .of_continuous_injective_isOpenMap
      (C.continuous_localFullnessQuotient hδ' b hCN (hn b) hMapN) hInjN ?_
    intro U hU
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    exact C.localFullness_of_originalPacket_pairClass hε hπ hPacket hCap hδ' b hCN
      (hn b) hMapN hInjN
      (fun s ↦ hT₂ s.val (hT₂N.trans s.property.le) b _) r (hU.mem_nhds hr)
  refine ⟨{
    neck := N
    neck_pos := hNpos
    original_neck_le := hCN
    nonstationary := hn
    open_image := fun b ↦ (hOpen b).isOpen_range
    chart := fun b ↦ collarOfOpenEmbedding hNpos
      (C.localFullnessQuotient hδ' b hCN (hn b)) (hOpen b)
    chart_eq := ?_
    class_add := fun b r ↦ hT₂ r.val (hT₂N.trans r.property.le) b _
    energy_add := fun b r ↦ hEnergy b r.val (hN₁N.trans r.property.le) }⟩
  intro b t
  exact collarOfOpenEmbedding_apply_coe hNpos
    (C.localFullnessQuotient hδ' b hCN (hn b)) (hOpen b) t

end JainFirst.Pairwise.NativeTrineCoherentCollar
