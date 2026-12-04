module

public import JainFirst.Floer.RoundDiscProductDomain
import all JainFirst.Floer.RoundDiscProductDomain
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-!
# Finite graph-factor decompositions of the actual native disc domain

The tangent models of the vertex and edge graph branes are finite indexed
products. This file constructs the corresponding decomposition on the
original closed spans of smooth boundary-compatible raw jets. Both inverse
maps act on the value and both Cartesian derivative slots. No abstract
identification of Sobolev completions is assumed.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 3200000

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- Literal composition on all three original raw slots. -/
theorem graphDiscJetMap_comp (L : E →L[ℝ] F) (R : F →L[ℝ] H)
    {P : ℂ → Submodule ℝ E} {Q : ℂ → Submodule ℝ F} {S : ℂ → Submodule ℝ H}
    (hL : ∀ z ∈ discBoundary, ∀ v ∈ P z, L v ∈ Q z)
    (hR : ∀ z ∈ discBoundary, ∀ v ∈ Q z, R v ∈ S z)
    (x : W(P)) :
    realCompactDiscJetMapL R hR (realCompactDiscJetMapL L hL x) =
      realCompactDiscJetMapL (R.comp L) (fun z hz v hv ↦ hR z hz _ (hL z hz v hv)) x := by
  apply Subtype.ext
  change compactDiscRawSlotMapLp R (compactDiscRawSlotMapLp L x.val) =
    compactDiscRawSlotMapLp (R.comp L) x.val
  apply Lp.ext
  filter_upwards [compactDiscRawSlotMapLp_ae R (compactDiscRawSlotMapLp L x.val),
    compactDiscRawSlotMapLp_ae L x.val, compactDiscRawSlotMapLp_ae (R.comp L) x.val]
    with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

/-- The literal identity on the completed native carrier. -/
theorem graphDiscJetMap_id (P : ℂ → Submodule ℝ E) (x : W(P)) :
    realCompactDiscJetMapL (ContinuousLinearMap.id ℝ E) (fun _ _ _ hv ↦ hv) x = x := by
  apply Subtype.ext
  change compactDiscRawSlotMapLp (ContinuousLinearMap.id ℝ E) x.val = x.val
  apply Lp.ext
  filter_upwards [compactDiscRawSlotMapLp_ae (ContinuousLinearMap.id ℝ E) x.val] with z h
  rw [h]
  rfl

/-- A zero finite-coordinate map gives the actual zero completed vector. -/
theorem graphDiscJetMap_zero (P : ℂ → Submodule ℝ E) (Q : ℂ → Submodule ℝ F)
    (x : W(P)) :
    realCompactDiscJetMapL (0 : E →L[ℝ] F) (fun z _ _ _ ↦ (Q z).zero_mem) x = 0 := by
  apply Subtype.ext
  change compactDiscRawSlotMapLp (0 : E →L[ℝ] F) x.val = 0
  apply Lp.ext
  filter_upwards [compactDiscRawSlotMapLp_ae (0 : E →L[ℝ] F) x.val,
    Lp.coeFn_zero (F × F × F) p μ] with z h hz
  rw [h, hz]
  rfl

section FiniteFactors

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The literal coordinatewise boundary planes on the original finite
graph-factor tangent model. -/
def graphDiscPiPlanes (P : ι → ℂ → Submodule ℝ E) (z : ℂ) : Submodule ℝ (ι → E) :=
  Submodule.pi Set.univ (fun i ↦ P i z)

@[simp] theorem mem_graphDiscPiPlanes (P : ι → ℂ → Submodule ℝ E) (z : ℂ) (v : ι → E) :
    v ∈ graphDiscPiPlanes P z ↔ ∀ i, v i ∈ P i z := by
  simp [graphDiscPiPlanes, Submodule.mem_pi]

/-- Read the original value and both derivative slots in every graph
factor; each reader preserves its exact boundary plane. -/
def graphDiscPiSplitL (P : ι → ℂ → Submodule ℝ E) :
    W(graphDiscPiPlanes P) →L[ℝ] (i : ι) → W(P i) :=
  ContinuousLinearMap.pi fun i ↦ realCompactDiscJetMapL
    (ContinuousLinearMap.proj i)
    (fun z _ v hv ↦ (mem_graphDiscPiPlanes P z v).1 hv i)

/-- Insert one factor into all three original graph raw slots. -/
def graphDiscPiInsertL (P : ι → ℂ → Submodule ℝ E) (i : ι) :
    W(P i) →L[ℝ] W(graphDiscPiPlanes P) :=
  realCompactDiscJetMapL (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i)
    (by
      intro z hz v hv
      apply (mem_graphDiscPiPlanes P z _).2
      intro j
      by_cases h : i = j
      · subst j
        simpa using hv
      · simpa [h] using (P j z).zero_mem)

/-- Reassemble the actual completed graph jet by its finite sum of
literal factor insertions. -/
def graphDiscPiJoinL (P : ι → ℂ → Submodule ℝ E) :
    ((i : ι) → W(P i)) →L[ℝ] W(graphDiscPiPlanes P) :=
  ∑ i, (graphDiscPiInsertL (p := p) P i).comp (ContinuousLinearMap.proj i)

@[simp] theorem graphDiscPiSplitL_insert (P : ι → ℂ → Submodule ℝ E)
    (i j : ι) (x : W(P i)) :
    graphDiscPiSplitL P (graphDiscPiInsertL P i x) j =
      if h : i = j then h ▸ x else 0 := by
  change realCompactDiscJetMapL (ContinuousLinearMap.proj j) _
    (realCompactDiscJetMapL (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i) _ x) = _
  rw [graphDiscJetMap_comp]
  by_cases h : i = j
  · subst j
    simp only [dif_pos rfl]
    have he : (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i) = ContinuousLinearMap.id ℝ E := by
      ext v
      simp
    simp only [he]
    exact graphDiscJetMap_id (P i) x
  · simp only [dif_neg h]
    have he : (ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i) = (0 : E →L[ℝ] E) := by
      ext v
      simp [h]
    simp only [he]
    exact graphDiscJetMap_zero (P i) (P j) x

/-- The entire original raw graph jet is determined by its actual
factor readers. -/
theorem graphDiscPiSplitL_injective (P : ι → ℂ → Submodule ℝ E) :
    Injective (graphDiscPiSplitL (p := p) P) := by
  intro x y he
  apply Subtype.ext
  apply Lp.ext
  have h (i : ι) :
      compactDiscRawSlotMapLp (ContinuousLinearMap.proj i) x.val =
        compactDiscRawSlotMapLp (ContinuousLinearMap.proj i) y.val :=
    congrArg Subtype.val (congrFun he i)
  have ha (i : ι) : ∀ᵐ z ∂μ,
      compactDiscRawSlotMap (ContinuousLinearMap.proj i) (x.val z) =
        compactDiscRawSlotMap (ContinuousLinearMap.proj i) (y.val z) := by
    filter_upwards [compactDiscRawSlotMapLp_ae (ContinuousLinearMap.proj i) x.val,
      compactDiscRawSlotMapLp_ae (ContinuousLinearMap.proj i) y.val] with z hx hy
    rw [← hx, ← hy, h i]
  filter_upwards [Filter.eventually_all.2 ha] with z hz
  apply Prod.ext
  · funext i
    exact congrArg Prod.fst (hz i)
  · apply Prod.ext
    · funext i
      exact congrArg (fun v ↦ v.2.1) (hz i)
    · funext i
      exact congrArg (fun v ↦ v.2.2) (hz i)

@[simp] theorem graphDiscPiSplitL_join (P : ι → ℂ → Submodule ℝ E)
    (x : (i : ι) → W(P i)) :
    graphDiscPiSplitL P (graphDiscPiJoinL P x) = x := by
  funext j
  simp only [graphDiscPiJoinL, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, map_sum, Finset.sum_apply, graphDiscPiSplitL_insert]
  simp

@[simp] theorem graphDiscPiJoinL_split (P : ι → ℂ → Submodule ℝ E)
    (x : W(graphDiscPiPlanes P)) :
    graphDiscPiJoinL P (graphDiscPiSplitL P x) = x :=
  graphDiscPiSplitL_injective P (graphDiscPiSplitL_join P _)

/-- The finite indexed product decomposition of the literal original
native disc completion. In particular this applies to all vertices or
all edge pairs at once, with their original boundary planes. -/
def graphDiscPiDomainEquiv (P : ι → ℂ → Submodule ℝ E) :
    W(graphDiscPiPlanes P) ≃L[ℝ] ((i : ι) → W(P i)) :=
  ContinuousLinearEquiv.equivOfInverse (graphDiscPiSplitL P) (graphDiscPiJoinL P)
    (graphDiscPiJoinL_split P) (graphDiscPiSplitL_join P)

/-- The domain equivalence reads the actual raw value and both Cartesian
derivatives in each original factor. -/
theorem graphDiscPiDomainEquiv_val (P : ι → ℂ → Submodule ℝ E)
    (x : W(graphDiscPiPlanes P)) (i : ι) :
    (graphDiscPiDomainEquiv P x i).val =
      compactDiscRawSlotMapLp (ContinuousLinearMap.proj i) x.val := rfl

end FiniteFactors

end JainFirst.NativeInterface.V2
