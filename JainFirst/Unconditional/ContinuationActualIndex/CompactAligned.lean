module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactCoherent
public import JainFirst.Unconditional.ContinuationActualIndex.CompactRestore

/-! Recover actual compact boundary tangent frames while retaining exactly the relative degree of the two state operators. -/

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


def RegularGauge (u : C(Square,Target)) (g : Gauges) : Prop :=
  (∀ d, g d 0 = ContinuousLinearEquiv.refl ℝ Fibre) ∧
  (∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).toContinuousLinearMap) Width) ∧
  (∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).symm.toContinuousLinearMap) Width) ∧
  ∀ d t, t ∈ Width → ∀ x y, modelSymplecticForm u (g d t x) (g d t y) =
      modelSymplecticForm u x y

theorem RegularGauge.extend {g : Gauges} (h : RegularGauge u g) :
    ∃ Z : Square → Fibre ≃L[ℝ] Fibre, SquareExtension u g Z := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  obtain ⟨Z,hZ,_,hσ,hf,he⟩ := exists_square g h0 h1 h2 (fun x y ↦ modelSymplecticForm u x y) h3
  exact ⟨Z,hZ,hσ,hf,he⟩

theorem axial_one (B : Bool → ChordInterval → H n ≃L[ℂ] H n) : axialBoundaryFrames B 1 = B := by
  funext b t
  apply ContinuousLinearEquiv.ext
  funext x
  change toLinearIsometryEquiv (1 : U n) (B b t x) = _
  simp

theorem aligned_loop {n : ℕ} (hn : Module.finrank ℝ Fibre = 2 * (n+1))
    (g h : Gauges) (hg : RegularGauge u g) (hh : RegularGauge v h)
    (F : Bool → ℝ → Fibre → Fibre)
    (hu : Flows T g F) (hv : Flows S h F)
    (Q R : Ends) (L : Bool → Bool → Fibre → Prop)
    (hQ : Tangents T Q L) (hR : Tangents S R L)
    (hface : ∀ (d : Bool) (t : ChordInterval), u (face d,t) = v (face d,t))
    (P P' : Planes) (k l : ℤ)
    (h₀ : Normalized u (traces g P) (ends g Q) k)
    (h₁ : Normalized v (traces h P') (ends h R) l) :
    ∃ (X Y : Square → Model n ≃L[ℝ] Fibre)
      (E F' : Bool → ChordInterval → Model n ≃L[ℂ] Model n) (Θ : Path (1 : Circle) 1),
      Reads u X P E ∧ Reads v Y P' F' ∧
      (∀ d t x, (T.tangentFromModel (face d,t) (X (face d,t) x) : Fibre) =
        (S.tangentFromModel (face d,t) (Y (face d,t) x) : Fibre)) ∧
      (∀ t, Θ t = relativeComplexFramePhase E F' t) ∧ k - l = Circle.degree Θ := by
  obtain ⟨e,f,Ω,V,A,B,Γ,he,hf,hΩ,hV,hA,hB,hAP,hBP,hAL,hBL,hEnd,hΓ,hI⟩ :=
    measured_loop T S hn g h F hu hv Q R L hQ hR hface P P' k l h₀ h₁
  obtain ⟨C,hC⟩ := exists_compactAxialGauge V
  have hc (d : Bool) : C (face d) = V d := hC d
  obtain ⟨Z,hZ⟩ := hg.extend
  obtain ⟨Y,hY⟩ := hh.extend
  have hmatch := agree_ends T S g h F hu hv Z Y hZ hY e f C (fun d x ↦ by rw [hc]; exact hV d x)
  have heq (d b : Bool) : trineMaslovFramePlane (axialBoundaryFrames A C b (face d)) =
      trineMaslovFramePlane (B b (face d)) := by
    rw [axial_plane,hc]
    exact hEnd d b
  have hphase : ∀ t, Γ t = relativeComplexFramePhase (axialBoundaryFrames A C) B t := by
    intro t
    exact (hΓ t).trans (congrFun (relativeComplexFramePhase_left_axialFrame
      A B (fun r ↦ stripUnitaryComplexFrame (C r))) t).symm
  have hBR := read_planes P' h Y hY f B 1 hBP
  rw [axial_one] at hBR
  obtain ⟨X₀,X₁,E,F',Θ,h₀',h₁',ha,hΘ,hD⟩ := restore_pair T S Ω hΩ
    (fromCoordinates Z e C) (fromCoordinates Y f 1)
    (fromCoordinates_continuous Z hZ.1 e C) (fromCoordinates_continuous Y hY.1 f 1)
    (fromCoordinates_area Z hZ.2.1 e he C Ω hΩ) (fromCoordinates_area Y hY.2.1 f hf 1 Ω hΩ)
    hface hmatch P P' (axialBoundaryFrames A C) B (continuous_axialBoundaryFrames A hA C) hB
    (read_planes P g Z hZ e A C hAP) hBR (axial_isotropic Ω hΩ A C hAL)
    (fun b t ↦ SymplecticForm.isIsotropic_iff.mp (hBL b t).isIsotropic) heq Γ hphase
  exact ⟨X₀,X₁,E,F',Θ,h₀',h₁',ha,hΘ,hI.trans hD⟩


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
