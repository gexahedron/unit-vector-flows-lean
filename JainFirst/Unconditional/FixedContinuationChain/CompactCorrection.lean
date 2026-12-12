module

public import JainFirst.Unconditional.FixedContinuationChain.CompactAxes

/-! Compatibility of the canonical complex coordinates at any joined end. The chord path is retained for every transverse time, including the corners. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationChain.Compact

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open scoped Matrix.Norms.Elementwise

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => (D → R²)
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => (ite (d = true) chordFinish chordStart)
local notation "Endo" => (Fibre →L[ℝ] Fibre)


local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Gauges" => Bool → ℝ → Fibre ≃L[ℝ] Fibre
local notation "Ends" => Bool → Bool → Submodule ℝ Fibre
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance compactCorrectionFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Pairwise.TrineAmbient Pairwise.NativeSelectedStageChainFredholm
open Matrix Matrix.UnitaryGroup
variable {n : ℕ}



open Bundle CategoryTheory
open scoped TauCeti.ComplexManifold

local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)
local notation "V" => H (n+1)
local notation "RealV" => realSubspace (Fin (n+1))
local notation "CF" => V ≃L[ℂ] V
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Key" => (I → Target) × (ℝ → Fibre → Fibre)
local notation "Brane" => BraneData (sphereProductModel D) (D → UnitSphere)


namespace Measured

variable (m : Measured D n) (C : C(I,U (n+1)))

theorem chart_continuous : Continuous fun z ↦ (m.chart C z).toContinuousLinearMap :=
  fromCoordinates_continuous m.gauge m.coherent.1 m.e C

def principal : C(Square,AlmostComplexStructure V) :=
  ⟨pulled m.map (m.chart C),pulled_continuous m.map (m.chart C) (chart_continuous m C)⟩

theorem principal_compatible (z : Square) : m.form.Compatible (m.principal C z) :=
  pulled_compatible m.form (m.chart C)
    (fromCoordinates_area m.gauge m.coherent.2.1 m.e m.hermitian C m.form m.form_eq) z

def correction : I × Square → V ≃L[ℝ] V :=
  trineMaslovCompatibleGauge m.form m.form_eq (m.principal C) (principal_compatible m C)

def corrected : Square → V ≃L[ℝ] Fibre := restored (m.chart C) (m.correction C)

def correctedPlanes (d b : Bool) : Submodule ℝ V :=
  (m.plane d b).map ((stripUnitaryComplexFrame (C (face d))).toLinearMap.restrictScalars ℝ)

theorem correctedPlanes_mem {B : Bool → Brane} (hm : m.SameTraces B) (d b : Bool) (x : V) :
    x ∈ m.correctedPlanes C d b ↔ (B b).TangentAt (m.map (face d,face b))
      (m.T.tangentFromModel (face d,face b) (m.chart C (face d,face b) x)) := by
  let W := stripUnitaryRealEquiv (C (face d))
  obtain ⟨y,rfl⟩ := (m.e.trans W).surjective x
  have he : m.chart C (face d,face b) (W (m.e y)) = m.g d (edge b) y := by
    change m.gauge (face d,face b) (m.e.symm (W.symm (W (m.e y)))) = _
    rw [W.symm_apply_apply,m.e.symm_apply_apply,m.coherent.2.2.2]
    cases b <;> rfl
  change W (m.e y) ∈ m.correctedPlanes C d b ↔ (B b).TangentAt _
    (m.T.tangentFromModel _ (m.chart C _ (W (m.e y))))
  rw [he]
  refine Iff.trans ?_ (hm d b (m.g d (edge b) y))
  change W (m.e y) ∈ ((ends m.g m.Q d b).map m.e.toLinearMap).map W.toLinearMap ↔
    y ∈ ends m.g m.Q d b
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,he⟩
    have he' : z = y := m.e.injective (W.injective he)
    exact he' ▸ hz
  · intro hy
    exact ⟨_,⟨y,hy,rfl⟩,rfl⟩

private theorem gauge_eq {Ω Ω' : SymplecticForm V} (h : ∀ x y, (inner ℂ x y).im = Ω x y)
    (h' : ∀ x y, (inner ℂ x y).im = Ω' x y)
    (A B : C(Square,AlmostComplexStructure V))
    (ha : ∀ z, Ω.Compatible (A z)) (hb : ∀ z, Ω'.Compatible (B z))
    (s : I) (z z' : Square) (he : A z = B z') :
    trineMaslovCompatibleGauge Ω h A ha (s,z) = trineMaslovCompatibleGauge Ω' h' B hb (s,z') := by
  have hs : Ω' = Ω := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact (h' x y).symm.trans (h x y)
  subst Ω'
  exact trineMaslovCompatibleGauge_eq_of_structure_eq Ω h A ha B hb s z z' he

variable {m C} {l : Measured D n} {J : C(I,U (n+1))} {ref : ((I → D → UnitSphere) × (ℝ → (D → EuclideanSpace ℝ (Fin 2)) → (D → EuclideanSpace ℝ (Fin 2)))) → I → EuclideanSpace ℂ (Fin (n+1)) → D → EuclideanSpace ℝ (Fin 2)}
  (hm : m.Agrees C ref) (hl : l.Agrees J ref)
  {d j : Bool} (he : m.key d = l.key j)

include hm hl he

theorem Agrees.correction_eq (τ t : I) :
    m.correction C (τ,(face d,t)) = l.correction J (τ,(face j,t)) := by
  apply gauge_eq
  have hp : m.map (face d,t) = l.map (face j,t) := congrFun (congrArg Prod.fst he) t
  have hc (x) : modelComparison m.T l.T (face d,t) (face j,t) (m.chart C (face d,t) x) =
      l.chart J (face j,t) x := by
    apply (l.T.tangentFromModel (face j,t)).injective
    rw [tangentFromModel_modelComparison,hm,hl,he]
  apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.injective
  apply ContinuousLinearMap.ext
  intro x
  change pulled m.map (m.chart C) (face d,t) x = pulled l.map (l.chart J) (face j,t) x
  apply (l.chart J (face j,t)).injective
  rw [← hc,pulled_apply,pulled_apply,modelComparison_intertwines m.T l.T hp,hc]

theorem Agrees.corrected_eq (t : I) (x : V) :
    (m.T.tangentFromModel (face d,t) (m.corrected C (face d,t) x) : Fibre) =
      (l.T.tangentFromModel (face j,t) (l.corrected J (face j,t) x) : Fibre) := by
  simp only [corrected,restored,ContinuousLinearEquiv.trans_apply,hm.correction_eq hl he]
  rw [hm,hl,he]

theorem Agrees.planes_eq (B : Bool → Brane) (tm : m.SameTraces B) (tl : l.SameTraces B)
    (b : Bool) : m.correctedPlanes C d b = l.correctedPlanes J j b := by
  ext x
  have hp : m.map (face d,face b) = l.map (face j,face b) := congrFun (congrArg Prod.fst he) _
  rw [correctedPlanes_mem m C tm,correctedPlanes_mem l J tl]
  change (B b).TangentAt _ (m.T.tangentFromModel _ _ : Fibre) ↔
    (B b).TangentAt _ (l.T.tangentFromModel _ _ : Fibre)
  rw [hm,hl,he,hp]

end Measured

end JainFirst.Unconditional.FixedContinuationChain.Compact
