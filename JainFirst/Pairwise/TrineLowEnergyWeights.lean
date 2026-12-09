module

public import JainFirst.Pairwise.TrineLowEnergyModuli
public import JainFirst.Pairwise.NativeCoefficientModuli
public import JainFirst.Pairwise.TrineGlobalCapWeights

/-! The native coefficient on the actual small-energy quotient. Relabelling the
two equal boundary subsets retains the same compactified strip map and its
integral polygon class. The proved two-element parametrization then computes
the finite coefficient sum. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold BigOperators

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeTorusWeights
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {D : StripData trineProductForm}

/-- A chord with the original native boundary labels and the same underlying path. -/
def nativeLabelChord (x : HamiltonianChord D globalTrine globalEquators) :
    HamiltonianChord D (nativeLabels false) (nativeLabels true) :=
  ⟨x.val,by rw [← globalTrine_eq_nativeLabels]; exact x.property.1,
    by rw [← globalEquators_eq_nativeLabels]; exact x.property.2.1,
    x.property.2.2.1,x.property.2.2.2⟩

variable {x y : HamiltonianChord D globalTrine globalEquators}

/-- Restoring the native labels changes neither the strip map nor its equation. -/
def nativeLabelStrip (u : Strip D x y) : Strip D (nativeLabelChord x) (nativeLabelChord y) where
  map := u.map
  atOutput := u.atOutput
  atInput := u.atInput
  atLower s := by rw [← globalTrine_eq_nativeLabels]; exact u.atLower s
  atUpper s := by rw [← globalEquators_eq_nativeLabels]; exact u.atUpper s
  smooth := u.smooth
  equation := u.equation
  finiteEnergy := u.finiteEnergy

/-- The same literal translation class with the native boundary labels restored. -/
def nativeLabelModuli (q : StripModuli x y) :
    StripModuli (nativeLabelChord x) (nativeLabelChord y) :=
  Quotient.map (fun u ↦ ⟨nativeLabelStrip u.val,u.property⟩)
    (fun _u _v h ↦ h) q

/-- The actual native polygon coefficient of a trine--equator translation class. -/
def trineModuliWeight {F : Type} [Field F] (lambda : Fin 3 → Fˣ)
    (q : StripModuli x y) : Fˣ :=
  nativeModuliWeight lambda (nativeLabelModuli q)

@[simp] theorem trineModuliWeight_mk {F : Type} [Field F] (lambda : Fin 3 → Fˣ)
    (u : {u : Strip D x y // u.Nonstationary}) :
    trineModuliWeight lambda (Quotient.mk (stripTranslation x y) u)=
      nativeStripWeight lambda (nativeLabelStrip u.val) := rfl

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian ε p)
  (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ globalTrine ∩ globalEquators,
    ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)

/-- The coefficient of a prescribed native arc is exactly its previously computed
geometric coefficient; it is independent of the extension of the almost complex structure. -/
theorem trineModuliWeight_prescribedArcClass {F : Type} [Field F]
    (lambda : Fin 3 → Fˣ) (other negative : Bool) (hε : 0<ε) :
    trineModuliWeight lambda (prescribedArcClass D ε hH hJ other negative hε)=
      globalArcWeight lambda other negative ε hε := by
  change nativeStripWeight lambda
      (nativeLabelStrip (prescribedArcStrip D ε hH hJ other negative hε))=
    nativeStripWeight lambda (labelledGlobalArcStrip other negative ε hε)
  unfold nativeStripWeight
  rw [Strip.polygonClass_eq_signedSquareClass,Strip.polygonClass_eq_signedSquareClass]
  rfl

/-- The proved canonical parametrization computes the coefficient sum over
the actual native filtered quotient, including its quotient-descended weight. -/
theorem prescribedLowEnergyModuli_weight_sum {F : Type} [Field F] [CharP F 2]
    (lambda : Fin 3 → Fˣ) (C : ℝ) (hC : 2≤C) (hε : 0<ε) (other : Bool)
    [Fintype (TrineLowEnergyModuli D ε hH C other)]
    (hbij : Function.Bijective (prescribedLowEnergyArc D ε hH hJ C hC hε other)) :
    (∑ q : TrineLowEnergyModuli D ε hH C other, (trineModuliWeight lambda q.val : F))=0 := by
  have hs := hbij.sum_comp
    (fun q : TrineLowEnergyModuli D ε hH C other ↦ (trineModuliWeight lambda q.val : F))
  rw [← hs]
  simp only [prescribedLowEnergyArc,trineModuliWeight_prescribedArcClass,Fintype.sum_bool]
  rw [globalArcWeight_pair_eq]
  exact CharTwo.add_self_eq_zero _

/-- At every sufficiently small scale, the native filtered moduli admit their
proved two-element enumeration and their full coefficient sum is zero in
characteristic two. -/
theorem exists_scaledTrine_lowEnergy_weight_sum {F : Type} [Field F] [CharP F 2]
    (lambda : Fin 3 → Fˣ)
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian 1 p)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) (hC : 2≤C) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ other : Bool,
      ∃ e : Bool ≃ TrineLowEnergyModuli (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
        letI := Fintype.ofEquiv Bool e
        (∑ q : TrineLowEnergyModuli (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
          (trineModuliWeight lambda q.val : F))=0 := by
  obtain ⟨ε₀,hε₀,hbij⟩ := exists_scaledTrine_lowEnergy_arc_bijective D hH hK hinter hJ C hC
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε other
  let e := Equiv.ofBijective _ (hbij ε hε other)
  refine ⟨e,?_⟩
  let _ := Fintype.ofEquiv Bool e
  exact prescribedLowEnergyModuli_weight_sum (D.scaleHamiltonian ε) ε
    (scaleHamiltonian_trine_hamiltonian D hH ε)
    (scaleHamiltonian_structure_on_intersection D ε hinter hJ)
    lambda C hC hε.1 other (hbij ε hε other)

end JainFirst.Pairwise.TrineAmbient
