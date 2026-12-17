module

public import JainFirst.Pairwise.OrdinaryStageBaseStripCarriers
public import JainFirst.Pairwise.OrdinaryStageBaseTubeRadius
public import JainFirst.Floer.V4.PairExistence.StationaryStripJets
import all JainFirst.Native.BlockF2FibreTransport

/-! Blockwise tube-radius normalization transports every jet slot and the
printed trace planes. It acts on the exact native completed domain and
retains the original analysis weight. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer GraphCoefficients JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "μ" => (volume.restrict openStrip : Measure (ℝ × ℝ))
abbrev baseClosedComplexStrip : Set ℂ := {z : ℂ | (z.re,z.im) ∈ Floer.closedStrip}
local notation "sC" => baseClosedComplexStrip

/-- The coordinates used in the normalized dart fibre are boundedly and
invertibly identified with the local physical tube coordinates. -/
def baseStripNormalizedFibre (r : V → ℝ) (hr : ∀ v, 0 < r v) : W ≃L[ℝ] (V → Z) :=
  ContinuousLinearEquiv.equivOfInverse (baseTubeLocalFibre G φ r)
    (baseTubeDartFibre G φ r) (baseTubeDartFibre_localFibre G φ r hr)
    (baseTubeLocalFibre_dartFibre G φ r hr)

omit [Fintype V] [DecidableEq V] [Fintype E] in
@[simp] theorem baseStripNormalizedFibre_apply (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (w : W) : baseStripNormalizedFibre G φ r hr w = baseTubeLocalFibre G φ r w := rfl

omit [Fintype V] [DecidableEq V] [Fintype E] in
@[simp] theorem baseStripNormalizedFibre_symm_apply (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (w : V → Z) : (baseStripNormalizedFibre G φ r hr).symm w = baseTubeDartFibre G φ r w := rfl

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem baseStripNormalizedFibre_mem (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (P : V → Bool → ℝ → Submodule ℝ Z) (side : Bool) (t : ℝ) (w : W) :
    baseStripNormalizedFibre G φ r hr w ∈ stripPiPlanes P side t ↔
      w ∈ baseStripPlanes G φ P side t := by
  rw [mem_baseStripPlanes, stripPiPlanes, Submodule.mem_pi]
  simp only [Set.mem_univ, true_implies, baseStripNormalizedFibre_apply, baseTubeLocalFibre_apply,
    vertexEndReadEquiv_apply]
  refine forall_congr' fun v ↦ ⟨?_, fun h ↦ (P v side t).smul_mem _ h⟩
  intro h
  have hh := (P v side t).smul_mem (r v)⁻¹ h
  simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt (hr v)), one_smul] using hh

variable (r : V → ℝ) (hr : ∀ v, 0 < r v)
  (δ : ℝ) (P : V → Bool → ℝ → Submodule ℝ Z) (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "A" => baseStripNormalizedFibre G φ r hr
local notation "X" => StripW1p δ (baseStripPlanes G φ P) p
local notation "X₀" v:max => StripW1p δ (P v) p

def baseStripNormalizedTransport : X ≃L[ℝ] StripW1p δ (stripPiPlanes P) p :=
  stripFibreTransport A δ (baseStripPlanes G φ P) (stripPiPlanes P)
    (fun side t w hw ↦ (baseStripNormalizedFibre_mem G φ r hr P side t w).mpr hw)
    (fun side t w hw ↦ (baseStripNormalizedFibre_mem G φ r hr P side t ((A).symm w)).mp
      (by
        change (A) ((A).symm w) ∈ (stripPiPlanes P side t : Set _)
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact hw)) p

/-- At the original analysis weight the normalized dart domain splits as
the true local Sobolev domains, with their original boundary planes. -/
def baseStripNormalizedSource : X ≃L[ℝ] (∀ v, X₀ v) :=
  (baseStripNormalizedTransport G φ r hr δ P p).trans (stripPiSourceEquiv δ P p)

local notation "L" => baseStripNormalizedSource G φ r hr δ P p

/-- The state and both derivatives all use the same normalized reindexing. -/
theorem baseStripNormalizedSource_ae (x : X) (v : V) :
    ((L) x v).val =ᵐ[μ] fun z ↦
      ((A) (x.val z).1 v, (A) (x.val z).2.1 v, (A) (x.val z).2.2 v) := by
  let y := baseStripNormalizedTransport G φ r hr δ P p x
  have hy : y.val =ᵐ[μ] fun z ↦ ((A) (x.val z).1,(A) (x.val z).2.1,(A) (x.val z).2.2) :=
    stripFibreTransport_ae ..
  filter_upwards [stripPiSourceEquiv_ae δ P p y v,hy] with z h₁ h₂
  change (stripPiSourceEquiv δ P p y v).val z = _
  rw [h₁]
  change ((y.val z).1 v,(y.val z).2.1 v,(y.val z).2.2 v) = _
  rw [h₂]

private theorem normalized_fibreJetMap_stripJet (B : W →L[ℝ] Z) (weight : ℝ)
    {ξ : ℝ × ℝ → W} (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) :
    fibreJetMap B (stripJet weight ξ z) = stripJet weight (B ∘ ξ) z := by
  have hn := stripClosed_mem_nhds hz
  have hd : fderiv ℝ (B ∘ ξ) z = B.comp (fderiv ℝ ξ z) :=
    (B.hasFDerivAt.comp z (((hξ z (mem_of_mem_nhds hn)).contDiffAt hn).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  simp only [stripJet, fderivWithin_of_mem_nhds hn, hd, map_smul, fibreJetMap_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply]

/-- Every actual smooth graph raw jet reads the corresponding local raw
jet, including weights, in the original coordinates of each tube. -/
theorem baseStripNormalizedSource_raw (x : X) {ξ : ℝ × ℝ → W}
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hx : x.val =ᵐ[μ] stripJet δ ξ) (v : V) :
    ((L) x v).val =ᵐ[μ] stripJet δ (fun z ↦ (A) (ξ z) v) := by
  let B := (ContinuousLinearMap.proj v).comp (A).toContinuousLinearMap
  filter_upwards [baseStripNormalizedSource_ae G φ r hr δ P p x v,hx,stripOpen_ae]
    with z h₁ h₂ hz
  rw [h₁,h₂]
  exact normalized_fibreJetMap_stripJet B δ hξ hz

/-- The independent local raw jets recover to a single actual raw jet in
the original graph completion. -/
theorem baseStripNormalizedSource_raw_of_locals (x : X) (ξ : V → (ℝ × ℝ → Z))
    (hξ : ∀ v, ContDiffOn ℝ ∞ (ξ v) Floer.closedStrip)
    (hx : ∀ v, ((L) x v).val =ᵐ[μ] stripJet δ (ξ v)) :
    ContDiffOn ℝ ∞ (fun z ↦ (A).symm (fun v ↦ ξ v z)) Floer.closedStrip ∧
      x.val =ᵐ[μ] stripJet δ (fun z ↦ (A).symm (fun v ↦ ξ v z)) := by
  let f := fun z ↦ (A).symm (fun v ↦ ξ v z)
  have hf : ContDiffOn ℝ ∞ f Floer.closedStrip :=
    (A).symm.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.2 hξ)
  refine ⟨hf, ?_⟩
  filter_upwards [ae_all_iff.2 (baseStripNormalizedSource_ae G φ r hr δ P p x),
    ae_all_iff.2 hx, stripOpen_ae] with z hz hxz ho
  have hc : ∀ v, fibreJetMap ((ContinuousLinearMap.proj v).comp (A).toContinuousLinearMap)
      (stripJet δ f z) = ((L) x v).val z := by
    intro v
    rw [normalized_fibreJetMap_stripJet _ δ hf ho, hxz v]
    congr 1
    funext w
    change (A) ((A).symm (fun i ↦ ξ i w)) v = ξ v w
    rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · apply (A).injective
    funext v
    exact (congrArg Prod.fst (hz v)).symm.trans (congrArg Prod.fst (hc v)).symm
  apply Prod.ext
  · apply (A).injective
    funext v
    exact (congrArg (Prod.fst ∘ Prod.snd) (hz v)).symm.trans
      (congrArg (Prod.fst ∘ Prod.snd) (hc v)).symm
  · apply (A).injective
    funext v
    exact (congrArg (Prod.snd ∘ Prod.snd) (hz v)).symm.trans
      (congrArg (Prod.snd ∘ Prod.snd) (hc v)).symm

/-- Read all the actual local continuous Sobolev values and return the
normalized dart value by the inverse constant linear fibre map. -/
def baseStripNormalizedValue
    (value : ∀ v, X₀ v →L[ℝ] C(sC,Z)) : X →L[ℝ] C(sC,W) where
  toFun x := ⟨fun z ↦ (A).symm (fun v ↦ value v ((L) x v) z),
    (A).symm.continuous.comp (continuous_pi fun v ↦ (value v ((L) x v)).continuous)⟩
  map_add' x y := by
    ext z : 1
    change (A).symm (fun v ↦ value v ((L) (x + y) v) z) = _
    simp only [map_add, Pi.add_apply]
    rw [show (fun v ↦ (value v ((L) x v) + value v ((L) y v)) z) =
      (fun v ↦ value v ((L) x v) z) + (fun v ↦ value v ((L) y v) z) from rfl, map_add]
    rfl
  map_smul' c x := by
    ext z : 1
    change (A).symm (fun v ↦ value v ((L) (c • x) v) z) = _
    simp only [map_smul, Pi.smul_apply]
    change (A).symm (c • (fun v ↦ value v ((L) x v) z)) =
      c • (A).symm (fun v ↦ value v ((L) x v) z)
    exact map_smul (A).symm c _
  cont := by
    have hc : IsClosed (sC : Set ℂ) :=
      (isClosed_Icc (a := (0 : ℝ)) (b := 1)).preimage Complex.continuous_im
    have : LocallyCompactSpace (sC : Set ℂ) := hc.locallyCompactSpace
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous (fun q : X × sC ↦ (A).symm (fun v ↦ value v ((L) q.1 v) q.2))
    apply (A).symm.continuous.comp
    refine continuous_pi fun v ↦ ?_
    have he : Continuous (fun q : C(sC,Z) × sC ↦ q.1 q.2) := continuous_eval
    exact he.comp ((((value v).continuous.comp ((continuous_apply v).comp
      (L).continuous)).comp continuous_fst).prodMk continuous_snd)

@[simp] theorem baseStripNormalizedValue_apply
    (value : ∀ v, X₀ v →L[ℝ] C(sC,Z)) (x : X) (z : sC) :
    baseStripNormalizedValue G φ r hr δ P p value x z =
      (A).symm (fun v ↦ value v ((L) x v) z) := rfl

/-- The same complex raw jet as in the repository's native tube interface. -/
def baseStripComplexRaw {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (weight : ℝ) (ξ : ℂ → F) (z : ℂ) : F × F × F :=
  stripJet weight (fun w : ℝ × ℝ ↦ ξ (w.1 + w.2 * Complex.I)) (z.re,z.im)

private theorem baseStripComplex_smooth_real {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ξ : ℂ → F} (hξ : ContDiffOn ℝ ∞ ξ sC) :
    ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ ξ (w.1 + w.2 * Complex.I)) Floer.closedStrip := by
  have hm : MapsTo Complex.equivRealProdCLM.symm Floer.closedStrip sC := by
    intro w hw
    change Complex.measurableEquivRealProd (Complex.measurableEquivRealProd.symm w) ∈ Floer.closedStrip
    rwa [Complex.measurableEquivRealProd.apply_symm_apply]
  have h := hξ.comp Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.contDiffOn hm
  convert h using 1
  funext w
  exact congrArg ξ (complexRealProd_symm_apply w).symm

/-- On any literal smooth raw jet, the normalized continuous Sobolev value
is the original graph raw coordinate, including on the strip boundaries. -/
theorem baseStripNormalizedValue_raw
    (value : ∀ v, X₀ v →L[ℝ] C(sC,Z))
    (hval : ∀ v (ξ : ℂ → Z) (x : X₀ v), ContDiffOn ℝ ∞ ξ sC →
      (stripComplexJets x : ℂ → Z × Z × Z) =ᵐ[complexStripMeasure] baseStripComplexRaw δ ξ →
      ∀ z : sC, value v x z = ξ z)
    (x : X) (ξ : ℂ → W) (hξ : ContDiffOn ℝ ∞ ξ sC)
    (hx : (stripComplexJets x : ℂ → W × W × W) =ᵐ[complexStripMeasure] baseStripComplexRaw δ ξ)
    (z : sC) : baseStripNormalizedValue G φ r hr δ P p value x z = ξ z := by
  rw [baseStripNormalizedValue_apply]
  apply (A).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext v
  let B := (ContinuousLinearMap.proj v).comp (A).toContinuousLinearMap
  have hs : ContDiffOn ℝ ∞ (B ∘ ξ) sC := B.contDiff.comp_contDiffOn hξ
  have hraw := baseStripNormalizedSource_raw G φ r hr δ P p x
    (baseStripComplex_smooth_real hξ) ((stripComplexJets_raw_iff x ξ).mp hx) v
  exact hval v (B ∘ ξ) ((L) x v) hs ((stripComplexJets_raw_iff ((L) x v) (B ∘ ξ)).mpr hraw) z

/-- Every state with actual smooth local complex raw jets admits a
single smooth graph raw jet at the same weight. -/
theorem baseStripNormalizedSource_complexRaw_of_locals (x : X) (ξ : V → (ℂ → Z))
    (hξ : ∀ v, ContDiffOn ℝ ∞ (ξ v) sC)
    (hx : ∀ v, (stripComplexJets ((L) x v) : ℂ → Z × Z × Z) =ᵐ[complexStripMeasure]
      baseStripComplexRaw δ (ξ v)) :
    ∃ ζ : ℂ → W, ContDiffOn ℝ ∞ ζ sC ∧
      (stripComplexJets x : ℂ → W × W × W) =ᵐ[complexStripMeasure] baseStripComplexRaw δ ζ := by
  let ζ := fun z : ℂ ↦ (A).symm (fun v ↦ ξ v z)
  refine ⟨ζ, (A).symm.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.2 hξ), ?_⟩
  apply (stripComplexJets_raw_iff x ζ).mpr
  exact (baseStripNormalizedSource_raw_of_locals G φ r hr δ P p x _
    (fun v ↦ baseStripComplex_smooth_real (hξ v))
    (fun v ↦ (stripComplexJets_raw_iff ((L) x v) (ξ v)).mp (hx v))).2

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseClosedComplexStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseClosedComplexStrip

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFibre

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFibre_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFibre_apply

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFibre_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFibre_symm_apply

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFibre_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFibre_mem

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedTransport

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource_ae

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource_raw

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource_raw_of_locals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource_raw_of_locals

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedValue

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedValue_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedValue_apply

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripComplexRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripComplexRaw

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedValue_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedValue_raw

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource_complexRaw_of_locals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource_complexRaw_of_locals
