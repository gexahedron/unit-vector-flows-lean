module

public import JainFirst.Pairwise.TrineStationaryIsolation
public import JainFirst.Pairwise.NativeLabelEquiv
public import JainFirst.Pairwise.TrineReindexedEnergy

/-! The proved open stationary singletons are transported to the original
native labels and to the literal three-coordinate product data. These are
the inactive factors used in the actual product insertion theorem. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.SplitProduct NativeTorusWeights TrineReindex
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Relabelling the stationary strip gives the actual stationary native strip. -/
@[simp] theorem nativeLabelStrip_stationary {D : StripData trineProductForm}
    (x : HamiltonianChord D globalTrine globalEquators) :
    nativeLabelStrip (chordStationaryStrip D x)=
      chordStationaryStrip D (nativeLabelChord x) :=
  chordStationaryStrip_unique D _ _ (fun _ ↦ rfl)

/-- Every stationary strip with the original native boundary labels is
isolated for all sufficiently small Hamiltonian scales. -/
theorem exists_scaledTrine_native_stationary_isOpen
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian 1 p)
    {U : Set TrineProduct} (hU : IsOpen U)
    (hCU : globalTrine ∩ globalEquators ⊆ U)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ x : HamiltonianChord (D.scaleHamiltonian ε) (nativeLabels false) (nativeLabels true),
        IsOpen ({chordStationaryStrip (D.scaleHamiltonian ε) x} :
          Set (Strip (D.scaleHamiltonian ε) x x)) := by
  obtain ⟨δ,hδ,ho⟩ := exists_scaledTrine_stationary_isOpen D hH hU hCU hJ
  refine ⟨δ,hδ,?_⟩
  intro ε hε a
  obtain ⟨x,rfl⟩ := nativeLabelChordEquiv.surjective a
  have hm := nativeLabelStripHomeomorph.isOpenMap _ (ho ε hε x)
  rw [Set.image_singleton] at hm
  change IsOpen ({nativeLabelStrip (chordStationaryStrip (D.scaleHamiltonian ε) x)} :
    Set (Strip (D.scaleHamiltonian ε) (nativeLabelChord x) (nativeLabelChord x))) at hm
  rw [nativeLabelStrip_stationary] at hm
  exact hm

/-- Reindexing a stationary strip gives the stationary strip at its tuple chord. -/
@[simp] theorem tupleStrip_stationary (D : StripData trineProductForm)
    (x : HamiltonianChord (piData D) (piLabels false) (piLabels true)) :
    tupleStrip D (chordStationaryStrip (piData D) x)=
      chordStationaryStrip D (tupleChord D x) :=
  chordStationaryStrip_unique D _ _ (fun _ ↦ rfl)

/-- The literal three-sphere product factors have open stationary
singletons, with no Fredholm or regularity premise. -/
theorem exists_scaledTrine_pi_stationary_isOpen
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian 1 p)
    {U : Set TrineProduct} (hU : IsOpen U)
    (hCU : globalTrine ∩ globalEquators ⊆ U)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ x : HamiltonianChord (piData (D.scaleHamiltonian ε)) (piLabels false) (piLabels true),
        IsOpen ({chordStationaryStrip (piData (D.scaleHamiltonian ε)) x} :
          Set (Strip (piData (D.scaleHamiltonian ε)) x x)) := by
  obtain ⟨δ,hδ,ho⟩ := exists_scaledTrine_native_stationary_isOpen D hH hU hCU hJ
  refine ⟨δ,hδ,?_⟩
  intro ε hε x
  apply (tupleStrip_isOpen_singleton_iff (D.scaleHamiltonian ε) _).1
  rw [tupleStrip_stationary]
  exact ho ε hε (tupleChord (D.scaleHamiltonian ε) x)

end JainFirst.Pairwise.TrineAmbient
