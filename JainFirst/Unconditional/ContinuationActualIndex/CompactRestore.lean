module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactPulled

/-! Make the aligned symplectic readout complex linear by deforming the same pulled-back structures. Retain the original boundary planes. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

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

variable {u v : C(ChordInterval × ChordInterval,D → UnitSphere)}
  (T : StripProductTransport u) (S : StripProductTransport v)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Pairwise.TrineAmbient Pairwise.NativeSelectedStageChainFredholm
open Matrix Matrix.UnitaryGroup
variable {n : ℕ}


def Reads (u : C(Square,Target)) (A : Square → H n ≃L[ℝ] Fibre)
    (P : Planes) (E : Bool → ChordInterval → H n ≃L[ℂ] H n) : Prop :=
  Continuous (fun q ↦ (A q).toContinuousLinearMap) ∧
  (∀ q x, A q (Complex.I • x) = modelStructure (u := u) (A q x)) ∧
  ∀ b s, (trineMaslovFramePlane (E b (stripParameter s))).map
    (A (stripParameter s,face b)).toLinearMap = P b s

def restored (A : Square → H n ≃L[ℝ] Fibre)
    (G : ChordInterval × Square → H n ≃L[ℝ] H n) (q : Square) : H n ≃L[ℝ] Fibre :=
  (G (1,q)).symm.trans (A q)

theorem restore (A : Square → H n ≃L[ℝ] Fibre)
    (hA : Continuous (fun q ↦ (A q).toContinuousLinearMap))
    (G : ChordInterval × Square → H n ≃L[ℝ] H n)
    (hG : Continuous fun z ↦ (G z).toContinuousLinearMap)
    (hJ : ∀ q x, G (1,q) (pulled u A q x) = Complex.I • G (1,q) x)
    (P : Planes) (E E' : Bool → ChordInterval → H n ≃L[ℂ] H n)
    (hr : ∀ b s, (trineMaslovFramePlane (E b (stripParameter s))).map
      (A (stripParameter s,face b)).toLinearMap = P b s)
    (he : ∀ b t, trineMaslovFramePlane (E' b t) =
       (trineMaslovFramePlane (E b t)).map (G (1,(t,face b))).toLinearMap) :
    Reads u (restored A G) P E' := by
  refine ⟨?_,?_,?_⟩
  · have hi := continuous_trineMaslov_equiv_symm G hG
    exact hA.clm_comp (hi.comp (continuous_const.prodMk continuous_id))
  · intro q x
    have h : (G (1,q)).symm (Complex.I • x) = pulled u A q ((G (1,q)).symm x) := by
      apply (G (1,q)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply,hJ,ContinuousLinearEquiv.apply_symm_apply]
    rw [restored,ContinuousLinearEquiv.trans_apply,h,pulled_apply]
    rfl
  intro b s
  rw [he,← Submodule.map_comp]
  have hid (q) : LinearMap.comp (restored A G q).toLinearMap (G (1,q)).toLinearMap =
      (A q).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact congrArg (A q) ((G (1,q)).symm_apply_apply x)
  rw [hid,hr]

theorem restore_pair (Ω : SymplecticForm (H n)) (hΩ : ∀ x y, (inner ℂ x y).im = Ω x y)
    (A B : Square → H n ≃L[ℝ] Fibre)
    (hA : Continuous (fun q ↦ (A q).toContinuousLinearMap))
    (hB : Continuous (fun q ↦ (B q).toContinuousLinearMap))
    (ha : ∀ q x y, modelSymplecticForm u (A q x) (A q y) = Ω x y)
    (hb : ∀ q x y, modelSymplecticForm v (B q x) (B q y) = Ω x y)
    (hface : ∀ (d : Bool) (t : ChordInterval), u (face d,t) = v (face d,t))
    (hab : ∀ d t x, (T.tangentFromModel (face d,t) (A (face d,t) x) : Fibre) =
      (S.tangentFromModel (face d,t) (B (face d,t) x) : Fibre))
    (P R : Planes) (E F : Bool → ChordInterval → H n ≃L[ℂ] H n)
    (hE : ∀ b, Continuous fun t ↦ (E b t : H n →L[ℂ] H n))
    (hF : ∀ b, Continuous fun t ↦ (F b t : H n →L[ℂ] H n))
    (hr : ∀ b s, (trineMaslovFramePlane (E b (stripParameter s))).map
      (A (stripParameter s,face b)).toLinearMap = P b s)
    (hs : ∀ b s, (trineMaslovFramePlane (F b (stripParameter s))).map
      (B (stripParameter s,face b)).toLinearMap = R b s)
    (hi : ∀ b t x, x ∈ trineMaslovFramePlane (E b t) →
      ∀ y ∈ trineMaslovFramePlane (E b t), Ω x y = 0)
    (hj : ∀ b t x, x ∈ trineMaslovFramePlane (F b t) →
      ∀ y ∈ trineMaslovFramePlane (F b t), Ω x y = 0)
    (hend : ∀ d b, trineMaslovFramePlane (E b (face d)) = trineMaslovFramePlane (F b (face d)))
    (Γ : Path (1 : Circle) 1) (hΓ : ∀ t, Γ t = relativeComplexFramePhase E F t) :
    ∃ (X Y : Square → H n ≃L[ℝ] Fibre) (E' F' : Bool → ChordInterval → H n ≃L[ℂ] H n)
      (Θ : Path (1 : Circle) 1), Reads u X P E' ∧ Reads v Y R F' ∧
      (∀ d t x, (T.tangentFromModel (face d,t) (X (face d,t) x) : Fibre) =
        (S.tangentFromModel (face d,t) (Y (face d,t) x) : Fibre)) ∧
      (∀ t, Θ t = relativeComplexFramePhase E' F' t) ∧ Circle.degree Γ = Circle.degree Θ := by
  let J : C(Square,AlmostComplexStructure (H n)) := ⟨pulled u A,pulled_continuous u A hA⟩
  let K : C(Square,AlmostComplexStructure (H n)) := ⟨pulled v B,pulled_continuous v B hB⟩
  have hJ : ∀ q, Ω.Compatible (J q) := pulled_compatible Ω A ha
  have hK : ∀ q, Ω.Compatible (K q) := pulled_compatible Ω B hb
  let G := trineMaslovCompatibleGauge Ω hΩ J hJ
  let H' := trineMaslovCompatibleGauge Ω hΩ K hK
  have hg := continuous_trineMaslovCompatibleGauge Ω hΩ J hJ
  have hh := continuous_trineMaslovCompatibleGauge Ω hΩ K hK
  have hgends (d : Bool) (z t : ChordInterval) : G (z,(face d,t)) = H' (z,(face d,t)) :=
    trineMaslovCompatibleGauge_eq_of_structure_eq Ω hΩ J hJ K hK z _ _
      (pulled_eq T S A B _ (hface d t) (hab d t))
  obtain ⟨E',F',Θ,he,hf,hΘ,hdeg⟩ := exists_trineMaslov_transportedFrameDegree Ω hΩ G H' hg hh
    (trineMaslovCompatibleGauge_area Ω hΩ J hJ) (trineMaslovCompatibleGauge_area Ω hΩ K hK)
    (trineMaslovCompatibleGauge_zero Ω hΩ J hJ) (trineMaslovCompatibleGauge_zero Ω hΩ K hK)
    hgends E F hE hF hi hj hend Γ hΓ
  refine ⟨restored A G,restored B H',E',F',Θ,?_,?_,?_,hΘ,hdeg⟩
  · exact restore A hA G hg (trineMaslovCompatibleGauge_one_intertwines Ω hΩ J hJ) P E E' hr he
  · exact restore B hB H' hh (trineMaslovCompatibleGauge_one_intertwines Ω hΩ K hK) R F F' hs hf
  intro d t x
  simp only [restored,ContinuousLinearEquiv.trans_apply,hgends,hab]


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
