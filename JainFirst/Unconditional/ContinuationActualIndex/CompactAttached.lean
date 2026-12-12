module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactWinding

/-! The geometric index formula from the two actual chart normalizations. The labels and their determinant sections can be fixed in advance. -/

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


open Bundle Pairwise.TrineAmbient
open scoped TauCeti.ComplexManifold
local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
variable {n : ℕ}


variable {ι : Type} (L : ι → Set (D → UnitSphere))
  (B : ι → BraneData (sphereProductModel D) (D → UnitSphere))
  (hB : ∀ i, (B i).Valid (sphereProductForm_isSymplectic D).isNondegenerate)
  (hL : ∀ i, (B i).support = L i)
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)


def Attached (a b : ι) (F : Bool → ℝ → Fibre → Fibre) (u : C(Square,Target)) (k : ℤ) : Prop :=
  ∃ (T : StripProductTransport u) (P : Planes) (g : Gauges) (Q : Ends)
    (hu₀ : ∀ t, u (t,chordStart) ∈ L a) (hu₁ : ∀ t, u (t,chordFinish) ∈ L b),
    Boundaries T L B hL P a b hu₀ hu₁ ∧ RegularGauge u g ∧ Flows T g F ∧
    Tangents T Q (fun d j w ↦ (B (if j then b else a)).TangentAt (u (face d,face j)) w) ∧
    Normalized u (traces g P) (ends g Q) k

theorem attached_difference [Nonempty D]
    (sec : ι → ∀ x : Target, (Det).Fiber x)
    (hsec : ∀ j, Continuous fun x ↦ (⟨x,sec j x⟩ : (Det).TotalSpace))
    (hray : ∀ j (x : L j), sec j x.val ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
        (plane_real L B hB hL j x))
    (a b : ι) (hu₀ : ∀ t, u (t,chordStart) ∈ L a) (hu₁ : ∀ t, u (t,chordFinish) ∈ L b)
    (hv₀ : ∀ t, v (t,chordStart) ∈ L a) (hv₁ : ∀ t, v (t,chordFinish) ∈ L b)
    (hface : ∀ (d : Bool) (t : ChordInterval), u (face d,t) = v (face d,t))
    (F : Bool → ℝ → Fibre → Fibre) {k l : ℤ}
    (hu : Attached L B hL a b F u k) (hv : Attached L B hL a b F v l) :
    k - l = closedLabelledThomWinding (X := TopCat.of Target) L Det sec hsec
      (fun i x ↦ ne_zero_of_mem_determinantSquareRay (hray i x))
      (closedSignedSquareDifference (X := TopCat.of Target) L a b u v hu₀ hu₁ hv₀ hv₁ (hface false) (hface true)) := by
  obtain ⟨T,P,g,Q,_,_,hp,hg,hu',hQ,h₀⟩ := hu
  obtain ⟨S,P',h,R,_,_,hp',hh,hv',hR,h₁⟩ := hv
  let W := fun (d j : Bool) (w : Fibre) ↦
    (B (if j then b else a)).TangentAt (u (face d,face j)) w
  have hr : Tangents S R W := by
    intro d j w
    unfold W
    rw [hface]
    exact hR d j w
  let n := Fintype.card D - 1
  have hn : Module.finrank ℝ Fibre = 2 * (n+1) := by
    have hc : n + 1 = Fintype.card D := Nat.sub_add_cancel Fintype.card_pos
    rw [hc]
    simp [Module.finrank_pi_fintype,mul_comm]
  obtain ⟨X,Y,E,E',Θ,hX,hY,he,hΘ,hI⟩ :=
    aligned_loop T S hn g h hg hh F hu' hv' Q R W hQ hr hface P P' k l h₀ h₁
  exact hI.trans (signed_winding T S L B hB hL sec hsec hray a b hu₀ hu₁ hv₀ hv₁ hface
    P P' hp hp' X Y E E' hX hY he Θ hΘ)


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
