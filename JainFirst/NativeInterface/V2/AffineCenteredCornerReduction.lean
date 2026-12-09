module

public import JainFirst.NativeInterface.V2.AffineCenteredCornerSpace
public import JainFirst.NativeInterface.V2.TreeMarkedComponentTransport
public import JainFirst.NativeInterface.V2.TreeLimitParentLabels
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredTreeRealization
import all JainFirst.NativeInterface.V2.AffineNormalizedMovingCornerLimits
import all JainFirst.NativeInterface.V2.AffineBackwardCoverage
import all JainFirst.NativeInterface.V2.AffineSewingCornerGraph
import all JainFirst.NativeInterface.V2.AffineCenteredCornerSpace
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.Floer.AffineHarmonicBodyParameters

/-! Every point of the actual fixed-label corner quotient has a
zero-seam presentation with normalized marked components. -/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open DomainTree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {O : Type} {n : ℕ}

/-- The positive harmonic chart recovers a conformal limit at the exact
zero-seam coordinates of its input tree. -/
theorem DomainTree.affineNormalizedCenteredSewingPatch_recovers (T : DomainTree O) (hT : T.Valid)
    (ds : ℕ → Domain T.sewnArity) (hd : ∀ k, ds k ∈ NormalizedDomain T.sewnArity)
    (h : ∃ r, TreeConformalLimit (T.affineNormalizedCenteredSewingPatch hT 0).parentLabels ds T r) :
    ∃ p : ℕ → SewingParameters T.edges T.bodyCount,
      (∀ᶠ k in atTop, SewingPositive (p k) ∧
        (T.affineNormalizedCenteredSewingPatch hT 0).parentDomain (p k) = ds k) ∧
      Tendsto p atTop (𝓝 (fun _ ↦ 0,T.bodyCenter hT)) := by
  obtain ⟨q,hq,hLim⟩ := T.affineNormalizedBodySewingPatch_recovers hT ds hd h
  let R := T.affineHarmonicBodyEndRadii hT
  let f := T.affineHarmonicBodyCompressionChart hT
  let p₀ : SewingParameters T.edges T.bodyCount := (fun _ ↦ 0,T.bodyCenter hT)
  have hf (p : SewingParameters T.edges T.bodyCount) :
      f p = T.affineHarmonicBodyCompressedParameters hT p :=
    T.affineBodyCompressionChartWith_apply hT R
      (T.affineHarmonicBodyEndRadii_input_contDiff hT) (T.affineHarmonicBodyEndRadii_output_contDiff hT) p
  have hSrc : p₀ ∈ f.source := by
    change p₀ ∈ (T.affineBodyCompressionChartWith hT R _ _).source
    unfold affineBodyCompressionChartWith movingAffineCompressionPartialHomeomorph
    exact mem_univ _
  have hZero : f p₀ = p₀ := (hf p₀).trans
    (affineBodyCompressedParametersWith_eq_of_nodal T hT R p₀ (fun _ ↦ rfl))
  have hTarg : p₀ ∈ f.target := hZero ▸ f.map_source hSrc
  have hInv : f.symm p₀ = p₀ :=
    (congrArg (fun z ↦ f.symm z) hZero.symm).trans (f.left_inv hSrc)
  let p (k : ℕ) := f.symm (q k)
  have hTendsto : Tendsto p atTop (𝓝 p₀) := by
    have H := (f.symm.continuousOn.continuousAt (f.open_target.mem_nhds hTarg)).tendsto.comp hLim
    rwa [hInv] at H
  refine ⟨p,?_,hTendsto⟩
  filter_upwards [hq,hLim.eventually (f.open_target.mem_nhds hTarg)] with k hk ht
  have hPhys : T.affineHarmonicBodyCompressedParameters hT (p k) = q k :=
    (hf (p k)).symm.trans (f.right_inv ht)
  have hp : SewingPositive (p k) := by
    intro e
    apply (T.affineBodyCompressedParametersWith_pos_iff hT R (p k) e).mp
    change 0 < (T.affineHarmonicBodyCompressedParameters hT (p k)).1 e
    rw [hPhys]
    exact hk.1 e
  refine ⟨hp,?_⟩
  rw [T.affineNormalizedCenteredSewingPatch_parent hT 0,hPhys]
  exact hk.2

namespace AffineCenteredChart

variable {X : Fin (n+1) → O}

def zeroSeam (A : AffineCenteredChart X) (u : Fin A.tree.bodyCount → ℝ) : A.ParameterCone :=
  ⟨((fun _ ↦ 0),u),fun _ ↦ le_rfl⟩

private theorem treeLimit_castParents {a b : ℕ} (e : a = b)
    {Y : Fin (a+1) → O} {ds : ℕ → Domain a} {T : DomainTree O}
    {r : Fin (T.edges+1) → ℕ → Floer.DiscAutomorphism}
    (h : TreeConformalLimit Y ds T r) :
    TreeConformalLimit (cast (congrArg (fun z ↦ Fin (z+1) → O) e) Y)
      (fun k ↦ cast (congrArg Domain e) (ds k)) T r := by
  cases e
  exact h

private theorem cast_normalizedParent {a b : ℕ} (e : a = b)
    (d : Domain a) (h : d ∈ NormalizedDomain a) :
    cast (congrArg Domain e) d ∈ NormalizedDomain b := by
  cases e
  exact h

private theorem cast_eq_of_heq_labels {a b : ℕ} (e : a = b)
    {Y : Fin (a+1) → O} {Z : Fin (b+1) → O} (h : HEq Y Z) (j : Fin (a+1)) :
    Z (Fin.cast (congrArg (·+1) e) j) = Y j := by
  cases e
  exact congrFun (eq_of_heq h).symm j

/-- All partial corners can be represented by actual normalized component
trees at their zero seams. The identification is the original positive graph. -/
theorem exists_centerChart_normalized (A : AffineCenteredChart X) (p : A.ParameterCone) :
    ∃ B : AffineCenteredChart X, B.vertex = 0 ∧
      (∀ v, B.tree.domain v ∈ NormalizedDomain (B.tree.arity v)) ∧
      (∀ v i, B.tree.labels v i ∈ range X) ∧
      A.intoCornerSpace p = B.intoCornerSpace (B.zeroSeam (B.tree.bodyCenter B.valid)) := by
  let T := A.tree
  let hT := A.valid
  let R := T.affineHarmonicBodyEndRadii hT
  let q := T.affineHarmonicBodyCompressedParameters hT
  let C := T.affineNormalizedBodySewingPatch hT 0
  obtain ⟨ps,hps,hlim⟩ := mem_closure_iff_seq_limit.1
    (sewingNonnegative_mem_closure_positive p.val p.property)
  have hQ (k : ℕ) : SewingPositive (q (ps k)) :=
    T.affineBodyCompressedParametersWith_positive hT R (ps k) (hps k)
  have hQ₀ : ∀ e, 0 ≤ (q p.val).1 e :=
    fun e ↦ (T.affineBodyCompressedParametersWith_nonneg_iff hT R p.val e).mpr (p.property e)
  have hqC : Continuous q :=
    (T.affineBodyCompressedParametersWith_contDiff hT R
      (T.affineHarmonicBodyEndRadii_input_contDiff hT) (T.affineHarmonicBodyEndRadii_output_contDiff hT)).continuous
  have hQt : Tendsto (fun k ↦ q (ps k)) atTop (𝓝 (q p.val)) :=
    (hqC.tendsto p.val).comp hlim
  obtain ⟨D,_,hCorner⟩ := T.affineNormalizedBodyTrackedCornerLimit hT (q p.val) hQ₀
  obtain ⟨φ,hL⟩ := hCorner (fun k ↦ q (ps k)) hQ hQt
  let U := D.tree
  let d (v : Fin (U.edges+1)) := (stableNormalizedDomain (hL.1.1 v) (U.domain v)).val
  let V := U.withComponentDomains d
  let ψ (v : Fin (V.edges+1)) (k : ℕ) :=
    (stableNormalizer (hL.1.1 v) (U.domain v)).symm.trans (φ v k)
  let ds₀ (k : ℕ) := C.parentDomain (q (ps k))
  have hNorm : TreeConformalLimit C.parentLabels ds₀ V ψ := hL.normalize_components
  have hN := hNorm.1
  have hAr : T.sewnArity = V.sewnArity := hNorm.2.1
  let ds (k : ℕ) := cast (congrArg Domain hAr) (ds₀ k)
  let Y := cast (congrArg (fun a ↦ Fin (a+1) → O) hAr) C.parentLabels
  have hF : TreeConformalLimit Y ds V ψ := treeLimit_castParents hAr hNorm
  have hLabels : V.affineParentLabels hN V.bodyCount = Y :=
    hF.affineParentLabels_eq V.bodyCount
  have hY : HEq Y X := (cast_heq _ C.parentLabels).trans A.labels_eq
  have hLab : HEq (V.affineNormalizedCenteredSewingPatch hN 0).parentLabels X :=
    (heq_of_eq hLabels).trans hY
  let B : AffineCenteredChart X := ⟨V,hN,0,hAr.symm.trans A.arity_eq,hLab⟩
  have hd (k : ℕ) : ds k ∈ NormalizedDomain V.sewnArity :=
    cast_normalizedParent hAr (ds₀ k) (T.affineNormalizedBodyParent hT (q (ps k))).property
  have hX : HEq C.parentLabels X := A.labels_eq
  have hRange (v : Fin (V.edges+1)) (i : Fin (V.arity v+1)) : V.labels v i ∈ range X := by
    obtain ⟨j,hj⟩ := hNorm.labels_mem_range v i
    refine ⟨Fin.cast (congrArg (·+1) A.arity_eq) j,?_⟩
    exact (cast_eq_of_heq_labels A.arity_eq hX j).trans hj
  have hLF : TreeConformalLimit B.patch.parentLabels ds V ψ := by
    change TreeConformalLimit (V.affineParentLabels hN V.bodyCount) ds V ψ
    rw [hLabels]
    exact hF
  obtain ⟨rs,hrs,hrlim⟩ := V.affineNormalizedCenteredSewingPatch_recovers hN ds hd ⟨ψ,hLF⟩
  obtain ⟨N,hNtail⟩ := eventually_atTop.1 hrs
  let shift (k : ℕ) := k+N
  have hSh : Tendsto shift atTop atTop := tendsto_add_atTop_nat N
  refine ⟨B,rfl,fun v ↦ (stableNormalizedDomain (hL.1.1 v) (U.domain v)).property,hRange,?_⟩
  apply (affineCenteredCornerProj_eq_iff X ⟨A,p⟩ ⟨B,B.zeroSeam (V.bodyCenter hN)⟩).mpr
  refine ⟨ps ∘ shift,rs ∘ shift,?_,hlim.comp hSh,hrlim.comp hSh⟩
  intro k
  let l := shift k
  have hl := hNtail l (Nat.le_add_left N k)
  refine ⟨hps l,hl.1,?_⟩
  have hA : A.patch.parentDomain (ps l) = ds₀ l :=
    T.affineNormalizedCenteredSewingPatch_parent hT A.vertex (ps l)
  have hD : HEq (ds l) (ds₀ l) := cast_heq _ _
  exact (heq_of_eq hA).trans ((heq_of_eq hl.2).trans hD).symm

end AffineCenteredChart
end JainFirst.NativeInterface.V2
