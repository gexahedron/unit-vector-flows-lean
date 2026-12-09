module

public import JainFirst.Unconditional.NativeLimitUniqueness.StripUniqueness
public import JainFirst.Unconditional.NativeStripConvergence.Main
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripCore
import all JainFirst.StripCompactnessRescaling

/-!
# Transport between lifts of the same original native moduli sequence

Equality of native unary moduli points gives literal real translations of
their physical strip maps. The supplied profile centres are shifted by
exactly these translations. Full endpoints, geometric energy, separation
parameters and the order of the broken components stay the original ones.
No invariance of arbitrary full-building convergence is postulated.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.UnaryStrip NativeInterface.V2 StripCompactness
  Gluing NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

section Physical

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}
  (w v : ℕ → Strip A input output) (t : ℕ → ℝ)
  (hmap : ∀ n, (v n).map = ((w n).longitudinalShift (t n)).map)

/-- Source translations give a literal identity on the original real strip. -/
theorem stripMap_source_translation (n : ℕ) (p : ℝ × ℝ) :
    stripMap (v n).map p = stripMap (w n).map (p + (t n,0)) := by
  rw [hmap n, Strip.longitudinalShift_map, stripMap_compactStripShift]
  exact congrArg (stripMap (w n).map) (Prod.ext rfl (add_zero p.2).symm)

/-- The same identity in the original complex source, for the disc readers. -/
theorem complexMap_source_translation (n : ℕ) (z : ℂ) :
    (v n).complexMap z = (w n).complexMap (z + (t n : ℂ)) := by
  change stripMap (v n).map (Complex.equivRealProdCLM z) = _
  rw [hmap n]
  exact (w n).longitudinalShift_complexMap (t n) z

/-- The original Hamiltonian geometric energies of two source lifts agree. -/
theorem source_translation_energy (n : ℕ) : (v n).energy = (w n).energy :=
  energy_eq_of_map_eq_shift (w n) (v n) (hmap n)

/-- The same original total-energy limit passes to the common physical lift. -/
theorem source_translation_energy_tendsto {energy : ℝ}
    (hE : Tendsto (fun n ↦ (v n).energy) atTop (𝓝 energy)) :
    Tendsto (fun n ↦ (w n).energy) atTop (𝓝 energy) :=
  hE.congr (source_translation_energy w v t hmap)

/-- Transport a compact profile reading to the common physical sequence.
The new centre is the supplied centre plus the exact source translation. -/
theorem source_translation_compact_values
    {i o : HamiltonianChord A L₀ L₁} (target : Strip A i o) (c : ℕ → ℝ)
    (hC : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n p ↦ stripMap (v n).map (p + (c n,0)))
        (stripMap target.map) atTop K) :
    ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n p ↦ stripMap (w n).map (p + (c n + t n,0)))
        (stripMap target.map) atTop K := by
  intro K hK hKS
  refine (hC K hK hKS).congr (Eventually.of_forall fun n p _ ↦ ?_)
  rw [stripMap_source_translation w v t hmap]
  congr 1
  apply Prod.ext
  · change (p.1 + c n) + t n = p.1 + (c n + t n)
    ring
  · change (p.2 + 0) + 0 = p.2 + 0
    ring

/-- A source translation changes only the overall centre of an original
broken reading. Its separation and ordered component representatives remain
exactly those of the supplied reading. -/
theorem stripBrokenConverges_source_translation
    {middle : HamiltonianChord A L₀ L₁}
    (u₀ : Strip A middle output) (u₁ : Strip A input middle)
    (hB : StripBrokenConverges A v u₀ u₁) : StripBrokenConverges A w u₀ u₁ := by
  obtain ⟨c,σ,hσ,hC,hE⟩ := hB
  refine ⟨fun n ↦ c n + t n, σ, hσ, ?_, source_translation_energy_tendsto w v t hmap hE⟩
  intro K hK hKS
  constructor
  · have H := source_translation_compact_values w v t hmap u₀ (fun n ↦ c n - σ n)
      (fun K hK hKS ↦ (hC K hK hKS).1) K hK hKS
    refine H.congr (Eventually.of_forall fun n p _ ↦ ?_)
    exact congrArg (fun r : ℝ ↦ stripMap (w n).map (p + (r,0)))
      (show c n - σ n + t n = c n + t n - σ n by ring)
  · have H := source_translation_compact_values w v t hmap u₁ (fun n ↦ c n + σ n)
      (fun K hK hKS ↦ (hC K hK hKS).2) K hK hKS
    refine H.congr (Eventually.of_forall fun n p _ ↦ ?_)
    exact congrArg (fun r : ℝ ↦ stripMap (w n).map (p + (r,0)))
      (show c n + σ n + t n = c n + t n + σ n by ring)

end Physical

section Native

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {a b : O} {input output : D.Generators a b}

/-- Two original configuration lifts of the same native moduli sequence
differ physically by actual longitudinal translations at every index.
These are source-coordinate translations only, with the original full chord
fibre and datum fixed. -/
theorem exists_source_shifts_of_moduliPoint_eq
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a,b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    (u u' : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output)
    (hpoint : ∀ n, moduliPoint D ![a,b] (unaryInputs D a b input) output (u n) =
      moduliPoint D ![a,b] (unaryInputs D a b input) output (u' n)) :
    ∃ t : ℕ → ℝ, ∀ n,
      (unaryConfigurationStrip D a b input output hData (u' n)).val.map =
        ((unaryConfigurationStrip D a b input output hData (u n)).val.longitudinalShift (t n)).map := by
  classical
  have H (n : ℕ) : ∃ t : ℝ,
      (unaryConfigurationStrip D a b input output hData (u' n)).val.map =
        ((unaryConfigurationStrip D a b input output hData (u n)).val.longitudinalShift t).map := by
    have hQ : stripPoint (D.pairData a b) input output
        (unaryConfigurationStrip D a b input output hData (u' n)) =
      stripPoint (D.pairData a b) input output
        (unaryConfigurationStrip D a b input output hData (u n)) := by
      rw [stripPoint_unaryConfigurationStrip hData input output d hLa hLb,
        stripPoint_unaryConfigurationStrip hData input output d hLa hLb, hpoint n]
    obtain ⟨t,ht⟩ := Quotient.exact hQ
    refine ⟨t,?_⟩
    rw [Strip.longitudinalShift_map]
    apply compactStripMap_ext
    intro s τ
    rw [compactStripShift_finite]
    exact ht s τ
  choose t ht using H
  exact ⟨t,ht⟩

end Native

end JainFirst.Unconditional.NativeLimitUniqueness
