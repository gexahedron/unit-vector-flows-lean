module

public import JainFirst.Pairwise.NativeLabelEquiv
public import JainFirst.Pairwise.TrineLowEnergyIsolation

/-! Complete finite sums in the actual native energy window, for every
ordered pair of native chords. The four-chord classification and the
endpoint exclusion fill the other fourteen fibres with the empty type;
the two remaining fibres are the previously computed two semicircles. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold Classical

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.SplitProduct NativeTorusWeights
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Every actual trine chord pair has a finite isolated fibre in the linear
energy window, and its complete coefficient sum vanishes in characteristic
two. The assertion is independent of the chosen finite enumeration. -/
theorem exists_scaledTrine_filtered_counts {F : Type} [Field F] [CharP F 2]
    (lambda : Fin 3 → Fˣ)
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian 1 p)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) (hC : 2≤C) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ x y : HamiltonianChord (D.scaleHamiltonian ε) globalTrine globalEquators,
        Finite (FilteredIsolatedStrip (C*ε) x y) ∧
        ∀ (fin : Fintype (FilteredIsolatedStrip (C*ε) x y)),
          let := fin
          (∑ q : FilteredIsolatedStrip (C*ε) x y,
            (trineModuliWeight lambda q.val.val : F))=0 := by
  obtain ⟨δ,hδ,hchord⟩ := exists_scaledTrine_fourChord_bijective D hH
  obtain ⟨γ,hγ,hshape⟩ := exists_scaledTrine_lowEnergy_endpoint_shape D hH hK hinter hJ C
  obtain ⟨ζ,hζ,hbij⟩ := exists_scaledTrine_lowEnergy_arc_bijective D hH hK hinter hJ C hC
  obtain ⟨η,hη,hisol⟩ := exists_scaledTrine_lowEnergy_isOpen D hH hK hinter hJ C
  refine ⟨min (min δ γ) (min ζ η),lt_min (lt_min hδ hγ) (lt_min hζ hη),?_⟩
  intro ε hε x y
  have hεδ : ε ∈ Ioo (0 : ℝ) δ :=
    ⟨hε.1,hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hεγ : ε ∈ Ioo (0 : ℝ) γ :=
    ⟨hε.1,hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hεζ : ε ∈ Ioo (0 : ℝ) ζ :=
    ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hεη : ε ∈ Ioo (0 : ℝ) η :=
    ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨input,rfl⟩ := (hchord ε hεδ).2 x
  obtain ⟨output,rfl⟩ := (hchord ε hεδ).2 y
  by_cases he : ∃ other : Bool, input=(other,true) ∧ output=(other,false)
  · obtain ⟨other,rfl,rfl⟩ := he
    let e := Equiv.ofBijective _ (hbij ε hεζ other)
    let f := lowEnergyIsolatedEquiv (D.scaleHamiltonian ε) ε
      (scaleHamiltonian_trine_hamiltonian D hH ε) C other (hisol ε hεη other)
    have : Finite (TrineLowEnergyIsolated (D.scaleHamiltonian ε) ε
        (scaleHamiltonian_trine_hamiltonian D hH ε) C other) :=
      Finite.of_equiv Bool (e.trans f.symm)
    refine ⟨inferInstance,?_⟩
    intro fin
    let := fin
    let := Fintype.ofEquiv Bool e
    calc
      (∑ q : TrineLowEnergyIsolated (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
        (trineModuliWeight lambda q.val.val : F)) =
          ∑ q : TrineLowEnergyModuli (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
            (trineModuliWeight lambda q.val : F) :=
        f.sum_comp (fun q ↦ (trineModuliWeight lambda q.val : F))
      _ = 0 := prescribedLowEnergyModuli_weight_sum (D.scaleHamiltonian ε) ε
        (scaleHamiltonian_trine_hamiltonian D hH ε)
        (scaleHamiltonian_structure_on_intersection D ε hinter hJ)
        lambda C hC hε.1 other (hbij ε hεζ other)
  · let : IsEmpty (FilteredIsolatedStrip (C*ε)
        (prescribedArcChord (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) input.1 input.2)
        (prescribedArcChord (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) output.1 output.2)) :=
      ⟨fun q ↦ he (hshape ε hεγ input output q.val.val q.property)⟩
    refine ⟨inferInstance,?_⟩
    intro fin
    let := fin
    exact Finset.sum_eq_zero fun q _ ↦ isEmptyElim q

/-- The complete finite energy-window cancellation holds with the original
native boundary labels, as required by the literal product count. -/
theorem exists_scaledTrine_filtered_native_counts {F : Type} [Field F] [CharP F 2]
    (lambda : Fin 3 → Fˣ)
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian 1 p)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) (hC : 2≤C) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ x y : HamiltonianChord (D.scaleHamiltonian ε) (nativeLabels false) (nativeLabels true),
        Finite (FilteredIsolatedStrip (C*ε) x y) ∧
        ∀ (fin : Fintype (FilteredIsolatedStrip (C*ε) x y)),
          let := fin
          (∑ q : FilteredIsolatedStrip (C*ε) x y,
            (nativeModuliWeight lambda q.val.val : F))=0 := by
  obtain ⟨δ,hδ,hcount⟩ := exists_scaledTrine_filtered_counts lambda D hH hK hinter hJ C hC
  refine ⟨δ,hδ,?_⟩
  intro ε hε a b
  obtain ⟨x,rfl⟩ := nativeLabelChordEquiv.surjective a
  obtain ⟨y,rfl⟩ := nativeLabelChordEquiv.surjective b
  have hc := hcount ε hε x y
  let e := (nativeLabelFilteredHomeomorph (x := x) (y := y) (C*ε)).toEquiv
  let := hc.1
  refine ⟨Finite.of_equiv (FilteredIsolatedStrip (C*ε) x y) e,?_⟩
  intro fin
  let : Fintype (FilteredIsolatedStrip (C*ε) (nativeLabelChord x) (nativeLabelChord y)) := fin
  let : Fintype (FilteredIsolatedStrip (C*ε) x y) := Fintype.ofFinite _
  calc
    (∑ q : FilteredIsolatedStrip (C*ε) (nativeLabelChordEquiv x) (nativeLabelChordEquiv y),
      (nativeModuliWeight lambda q.val.val : F)) =
        ∑ q : FilteredIsolatedStrip (C*ε) x y,
          (nativeModuliWeight lambda (e q).val.val : F) :=
      (e.sum_comp (fun q ↦ (nativeModuliWeight lambda q.val.val : F))).symm
    _ = ∑ q : FilteredIsolatedStrip (C*ε) x y,
          (trineModuliWeight lambda q.val.val : F) := by
      apply Finset.sum_congr rfl
      intro q _
      rfl
    _ = 0 := hc.2 inferInstance

end JainFirst.Pairwise.TrineAmbient
