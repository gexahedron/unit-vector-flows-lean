module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeSquare

/-! Transporting the physical principal through the based gauges preserves compatibility and both true endpoint paths. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open Floer Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

open TauCeti
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => (ite (d = true) chordFinish chordStart)

theorem transport_eq (σ : SymplecticForm V) (A : V ≃L[ℝ] V)
    (hA : ∀ v w, σ (A v) (A w) = σ v w) : σ.transport A.symm.toLinearEquiv = σ := by
  apply SymplecticForm.toBilinForm_injective
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change (σ.transport A.symm.toLinearEquiv) x y = σ x y
  rw [SymplecticForm.transport_apply]
  exact hA x y

theorem lagrangian_comap (σ : SymplecticForm V) (A : V ≃L[ℝ] V)
    (hA : ∀ v w, σ (A v) (A w) = σ v w) (P : Submodule ℝ V) (hp : σ.IsLagrangian P) :
    σ.IsLagrangian (P.comap A.toLinearMap) := by
  have he : P.comap A.toLinearMap = P.map A.symm.toLinearEquiv.toLinearMap := by
    ext x
    change A x ∈ P ↔ x ∈ P.map A.symm.toLinearEquiv.toLinearMap
    constructor
    · exact fun hx ↦ ⟨A x,hx,A.symm_apply_apply x⟩
    · rintro ⟨y,hy,hx⟩
      change A.symm y = x at hx
      rwa [← hx,A.apply_symm_apply]
  have h := hp.map_transport (e := A.symm.toLinearEquiv)
  rw [transport_eq σ A hA] at h
  rwa [he]

variable [FiniteDimensional ℝ V]
variable (g : Bool → ℝ → V ≃L[ℝ] V)
    (hzero : ∀ d, g d 0 = ContinuousLinearEquiv.refl ℝ V)
    (hg : ∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).toContinuousLinearMap) Width)
    (hi : ∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).symm.toContinuousLinearMap) Width)

variable (σ : SymplecticForm V)
    (hσ : ∀ d t, t ∈ Width → ∀ v w, σ (g d t v) (g d t w) = σ v w)

include hzero hg hi hσ in
theorem exists_principal
    (J : C(Square, AlmostComplexStructure V))
    (hJ : ∀ q, σ.Compatible (J q))
    (hJs : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)) closedStrip) :
    ∃ K : C(Square, AlmostComplexStructure V),
      (∀ q, σ.Compatible (K q)) ∧
      ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (K ∘ continuationIndexCompactifiedPoint)) closedStrip ∧
      (∀ z ∈ closedStrip, ∀ x, J (stripParameter z.1,chordParameter z.2) (map g z x) =
        map g z (K (stripParameter z.1,chordParameter z.2) x)) ∧
      ∀ d (t : ChordInterval), K (face d,t) =
        (J (face d,t)).transport (g d t).symm.toLinearEquiv := by
  obtain ⟨A,ha,hb,hω,hpoint,hside⟩ :=
    exists_square g hzero hg hi (fun x y ↦ σ x y) hσ
  let K (q : Square) := (J q).transport (A q).symm.toLinearEquiv
  let a : Square → Endo := fun q ↦ (A q).toContinuousLinearMap
  let b : Square → Endo := fun q ↦ (A q).symm.toContinuousLinearMap
  let j : Square → Endo := fun q ↦ (J q).toLinearMap.toContinuousLinearMap
  have hKq (q : Square) : (K q).toLinearMap.toContinuousLinearMap = (b q).comp ((j q).comp (a q)) := by
    apply ContinuousLinearMap.ext
    intro x
    exact AlmostComplexStructure.transport_apply (J q) (A q).symm.toLinearEquiv x
  have hJc : Continuous j := AlmostComplexStructure.continuous_iff.mp J.continuous
  have hKc : Continuous K := AlmostComplexStructure.continuous_iff.mpr
    ((hb.clm_comp (hJc.clm_comp ha)).congr fun q ↦ (hKq q).symm)
  refine ⟨⟨K,hKc⟩,?_,?_,?_,?_⟩
  · intro q
    have hc := (hJ q).transport (A q).symm.toLinearEquiv
    rw [transport_eq σ _ (hω q)] at hc
    exact hc
  · have hm : ContDiffOn ℝ ∞ (map g) closedStrip := map_contDiffOn g hg
    have hn : ContDiffOn ℝ ∞ (invMap g) closedStrip := invMap_contDiffOn g hi
    refine (hn.clm_comp (hJs.clm_comp hm)).congr fun z hz ↦ ?_
    let q := (stripParameter z.1,chordParameter z.2)
    change (K q).toLinearMap.toContinuousLinearMap = (invMap g z).comp ((j q).comp (map g z))
    rw [hKq]
    have he : A q = gauge g z := hpoint z hz
    simp only [a,b,he,map,invMap]
  · intro z hz x
    let q := (stripParameter z.1,chordParameter z.2)
    change J q (map g z x) = map g z (((J q).transport (A q).symm.toLinearEquiv) x)
    have he : A q = gauge g z := hpoint z hz
    rw [he,AlmostComplexStructure.transport_apply]
    exact ((gauge g z).apply_symm_apply (J q (gauge g z x))).symm
  · intro d t
    change (J (face d,t)).transport (A (face d,t)).symm.toLinearEquiv = _
    rw [hside]

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
