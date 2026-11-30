module

public import JainFirst.NativeInterface.V2.BlockPolygonSourceDifferential
public import JainFirst.NativeInterface.V2.PolygonCompactEndCore
public import JainFirst.NativeInterface.PolygonTransportedEndZero
public import JainFirst.NativeInterface.PolygonWeightedWindow
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.NativeInterface.PolygonSurfaceLp

/-! The exact domain-only residual has a common compact window in the original norm. -/

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {n : ℕ}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J) (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
  (X : Fin (n+1) → O) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "G" => blockFloerGeometry (L := L) P J hJ degree
local notation "D₀" => FloerGeometry.polygonData (blockFloerGeometry (L := L) P J hJ degree) n X (Subtype.val d₀)
local notation "B" => (Fin (n-2) → ℝ)

/-- The residual of transporting the original solution without any fibre displacement. -/
def harmonicBlockReferenceResidual (u : ℂ → M) (a : B) (w : ℂ) : E :=
  cylindricalPolygonResidual (Sₐ) d₀.val ((G).polygonData n X ((A).domain a))
    ((A).discTransport a) (u ∘ (A).discTransportInverse a) w

variable (u : ℂ → M) (hu : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ u d₀.val.surface)
  (hzero : PerturbedCR (I := I) (form := form) (d := d₀.val)
    (FloerGeometry.polygonData (blockFloerGeometry (L := L) P J hJ degree) n X d₀.val) u)

include hu hzero in
/-- The actual parameter-only residual vanishes in every open moving cylinder. -/
theorem harmonicBlockReferenceResidual_zero_end {a : B} (ha : a ∈ (A).transportParameters)
    (i : Fin (n+1)) {q : ℝ × ℝ} (hq : q ∈ interior (endHalfStrip (decide (i=0)))) :
    harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a (((D₀).endChart i).toFun q) = 0 := by
  have hTransport : (A).discTransport a ∘ ((D₀).endChart i).toFun =ᶠ[𝓝 q]
      (((G).polygonData n X ((A).domain a)).endChart i).toFun := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hq] with w hw
    exact blockFloerGeometry_harmonicSourceTransport_end P J hJ degree X hn d₀ a i hw
  have hC := (blockFloerGeometry_harmonicSobolev P J hJ degree X d₀.val hn δ).2
  have hτ := harmonicNormalizedSource_transport_contDiffOn hn d₀ a
  have hσ := harmonicNormalizedSource_inverse_contDiffOn hn d₀ ha
  have hσmap := (A).discTransportInverse_mapsTo ha
  have hInv := (A).discTransportInverse_left ha
  unfold harmonicBlockReferenceResidual
  exact cylindricalPolygonResidual_transport_reference_zero_end (G)
    (d := d₀.val) (e := (A).domain a) (S := Sₐ) (δ := δ)
    (blockFloerGeometry_matchesEnds P J hJ degree) X hC u hu hzero
    (τ := (A).discTransport a) (σ := (A).discTransportInverse a) hτ hσ hσmap hInv i hq hTransport

include hu hzero in
/-- The original open disc outside a single compact core has zero transported
reference residual for every admissible parameter. -/
theorem harmonicBlockReferenceResidual_compact_support :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ d₀.val.surface ∧
      ∀ a ∈ (A).transportParameters, ∀ w ∈ Floer.openDisc, w ∉ K →
        harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w = 0 := by
  obtain ⟨K,hK,hKd,hTail⟩ := exists_compact_core_of_stripEnds d₀.val (D₀).endChart 0 le_rfl
  refine ⟨K,hK,hKd,?_⟩
  intro a ha w hw hwK
  obtain ⟨i,q,hq,hLength,he⟩ := hTail w (DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw) hwK
  have ht : q.2 ∈ Ioo (0 : ℝ) 1 := by
    have hn : ¬ (q.2 = 0 ∨ q.2 = 1) := by
      intro heq
      have hB := ((D₀).endChart i).boundary q hq heq
      rw [he] at hB
      exact (not_lt_of_ge (le_of_eq (mem_sphere.mp hB).symm)) (mem_ball.mp hw)
    exact ⟨lt_of_le_of_ne hq.2.1 (fun ho ↦ hn (Or.inl ho.symm)),
      lt_of_le_of_ne hq.2.2 (fun ho ↦ hn (Or.inr ho))⟩
  have hInterior : q ∈ interior (endHalfStrip (decide (i=0))) := by
    apply (mem_interior_endHalfStrip_iff _ _).2
    refine ⟨?_,ht⟩
    by_cases hi : i = 0 <;> simpa [hi] using hLength
  rw [← he]
  exact harmonicBlockReferenceResidual_zero_end P J hJ degree X hn d₀ δ u hu hzero (a := a) ha i (q := q) hInterior

include hu hzero in
/-- One genuine finite-norm weighted window is enough for all transported reference
residuals on the normalized chart. -/
theorem exists_harmonicBlockReferenceResidual_window (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ (range d₀.val.puncture)ᶜ ∧
      ∃ window : Lp ℝ p (polygonSurfaceMeasure (Sₐ) d₀.val),
        (window =ᵐ[polygonSurfaceMeasure (Sₐ) d₀.val] fun w ↦ (Sₐ).weight w.val * χ w.val) ∧
        ∀ a ∈ (A).transportParameters, ∀ w ∈ Floer.openDisc,
          χ w • harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w =
            harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w := by
  obtain ⟨K,hK,hKd,hOff⟩ :=
    harmonicBlockReferenceResidual_compact_support P J hJ degree X hn d₀ δ u hu hzero
  obtain ⟨χ,hχ,_,hOne,hχc,hχs,hMem⟩ :=
    exists_polygonWeightedWindow (harmonicPolygonSobolevData_valid d₀.val hn δ) hK hKd p
  let x := hMem.toLp (fun z ↦ (Sₐ).weight z * χ z)
  refine ⟨χ,hχ,hχc,hχs,polygonSurfaceLpEquiv (Sₐ) d₀.val p x,?_,?_⟩
  · refine (polygonSurfaceLpEquiv_ae (Sₐ) d₀.val p x).trans ?_
    have hx : (x : ℂ → ℝ) =ᵐ[(Sₐ).measure.restrict d₀.val.surface] fun z ↦ (Sₐ).weight z * χ z := by
      rw [measure_restrict_polygonSurface]
      exact MemLp.coeFn_toLp hMem
    exact (ae_restrict_iff_subtype (measurableSet_polygonSurface d₀.val)).1 hx
  · intro a ha w hw
    by_cases hwK : w ∈ K
    · have hEq : χ w = 1 := interior_subset (hOne hwK)
      rw [hEq,one_smul]
    · rw [hOff a ha w hw hwK,smul_zero]

end JainFirst.NativeInterface.V2
