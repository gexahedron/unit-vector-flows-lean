module

public import JainFirst.Unconditional.DiscRawFullConvergence.NativeRecovery
public import JainFirst.NativeInterface.V2.UnaryConfigurationFill
public import JainFirst.Floer.HamiltonianStationaryStripCore
public import JainFirst.Floer.SplitProductIsolatedFactors
import all JainFirst.NativeInterface.V2.UnaryConfigurationStripTopology
import all JainFirst.Floer.StripCore

/-!
# Fill a raw recovered strip at its original marked domain

The conversion is to a native configuration of the same datum and full
ordered ends. Its inverse is the whole original strip, so its physical map,
energy and labelled integral class are retained, before any quotient collar.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscRawFullConvergence

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Positive original energy prevents stationarity of the literal map. -/
theorem recovery_nonstationary_of_energy_pos {A : StripData form} {L₀ L₁ : Set M}
    {x : HamiltonianChord A L₀ L₁} (g : Strip A x x) (hE : 0 < g.energy) :
    g.Nonstationary := by
  by_contra hn
  have hs := (SplitProduct.stationaryStrip_iff_not_nonstationary A g).2 hn
  rw [chordStationaryStrip_unique A x g hs, chordStationaryStrip_energy] at hE
  exact (lt_irrefl _) hE

/-- The other native strip fields are proofs about this same whole map. -/
theorem recoveredStrip_eq_of_map_eq {A : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord A L₀ L₁} {g h : Strip A input output}
    (hm : g.map = h.map) : g = h := by
  cases g
  cases h
  cases hm
  rfl

variable (D : NativeInterface.Geometry (form := form) L) (a b : O)
  (x : D.Generators a b)
  (hData : ∀ d : PolygonDomain 1, unaryMarkedData D (![a, b] : Fin 2 → O) d =
    ⟨UnaryStrip.polygonData (D.pairData a b) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
  (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))

/-- Fill at the supplied original marked domain. In the disc applications,
the energy positivity follows from the unchanged original disc class. -/
def recoveredConfiguration (g : Strip (D.pairData a b) x x) (hE : 0 < g.energy) :
    D.Configurations ![a, b] (unaryInputs D a b x) x :=
  unaryConfigurationOfStrip D a b x x hData d hLa hLb
    ⟨g, recovery_nonstationary_of_energy_pos g hE⟩

/-- Retain the whole strip, original marked domain, energy and labelled class. -/
theorem recoveredConfiguration_readback (g : Strip (D.pairData a b) x x)
    (hE : 0 < g.energy) :
    let u := recoveredConfiguration D a b x hData d hLa hLb g hE
    u.val.1 = d ∧ u.val.2.solution.energy = g.energy ∧
      (unaryConfigurationStrip D a b x x hData u).val = g ∧
      D.configurationClass ![a, b] (unaryInputs D a b x) x u =
        stripClassWithLabels D a b g := by
  let v := (⟨g, recovery_nonstationary_of_energy_pos g hE⟩ :
    {g : Strip (D.pairData a b) x x // g.Nonstationary})
  let u := unaryConfigurationOfStrip D a b x x hData d hLa hLb v
  have hm : (unaryConfigurationStrip D a b x x hData u).val = g :=
    recoveredStrip_eq_of_map_eq
      (unaryConfigurationStrip_ofStrip_map D a b x x hData d hLa hLb v)
  obtain ⟨hmark, _, henergy⟩ :=
    unaryConfigurationOfStrip_readback D a b x x hData d hLa hLb v
  have hclass := (unaryConfigurationStrip_readback D a b x x hData u).2.2.1
  rw [hm] at hclass
  exact ⟨hmark, henergy, hm, hclass⟩

end JainFirst.Unconditional.DiscRawFullConvergence
