module

public import JainFirst.Pairwise.TrineNativeScalarClassification
public import JainFirst.Pairwise.TrinePrescribedArcs

/-! Exhaustion of the actual native translation quotient by the two semicircles
at sufficiently small energy. The finite moduli type is a subtype of the native
quotient, and its two-element parametrization is proved surjective. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => ChordInterval × ChordInterval

/-- Equality to a translated semicircle determines both actual asymptotic chords. -/
theorem nativeStrip_endpoints_of_arc_translate
    {D : StripData trineProductForm} (ε : ℝ) (hε : 0<ε)
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (other negative : Bool) (a : ℝ)
    (ha : ∀ (s : ℝ) (t : ChordInterval), u.map (stripParameter s,t)=
      globalArcMap other negative ε hε (stripParameter (s+a),t)) :
    (∀ t, x.val t=globalArcEndPoint other true) ∧
      (∀ t, y.val t=globalArcEndPoint other false) := by
  have hm : u.map=compactStripShift a (globalArcMap other negative ε hε) := by
    apply compactStripMap_ext
    intro s t
    rw [compactStripShift_finite]
    exact ha s t
  constructor
  · intro t
    have h := congrArg (fun m : C(Square,TrineProduct) ↦ m (chordFinish,t)) hm
    simpa only [u.atInput,compactStripShift_apply,Native.BlockG2.lengthShift_finish,
      globalArcMap_finish] using h
  · intro t
    have h := congrArg (fun m : C(Square,TrineProduct) ↦ m (chordStart,t)) hm
    simpa only [u.atOutput,compactStripShift_apply,Native.BlockG2.lengthShift_start,
      globalArcMap_start] using h

/-- The prescribed structure restricts to the clean intersection after Hamiltonian scaling. -/
theorem scaleHamiltonian_structure_on_intersection
    (D : StripData trineProductForm) (ε : ℝ) {K : Set TrineProduct}
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ globalTrine ∩ globalEquators,
      ∀ w : TangentSpace I₃ p,
        (D.scaleHamiltonian ε).complexStructure.tangentEndomorphism (t,p) w=
          globalStructure p w := by
  intro t ht p hp w
  rw [StripData.scaleHamiltonian_structure]
  exact hJ t ht p (interior_subset (hinter hp)) w

/-- A translated arc has the unique ordered pair of endpoints of its clean component. -/
theorem prescribedStrip_endpoints_of_arc_translate
    (D : StripData trineProductForm) (ε : ℝ) (hε : 0<ε)
    (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian ε p)
    {input output : Bool × Bool}
    (u : Strip D (prescribedArcChord D ε hH input.1 input.2)
      (prescribedArcChord D ε hH output.1 output.2))
    (other negative : Bool) (a : ℝ)
    (ha : ∀ (s : ℝ) (t : ChordInterval), u.map (stripParameter s,t)=
      globalArcMap other negative ε hε (stripParameter (s+a),t)) :
    input=(other,true) ∧ output=(other,false) := by
  have hends := nativeStrip_endpoints_of_arc_translate ε hε u other negative a ha
  exact ⟨globalArcEndPoint_injective (hends.1 chordStart),
    globalArcEndPoint_injective (hends.2 chordStart)⟩

/-- Among all sixteen ordered pairs of the four actual constant chords, only
the two directed same-component pairs support a sufficiently small-energy strip. -/
theorem exists_scaledTrine_lowEnergy_endpoint_shape
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian 1 p)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ input output : Bool × Bool,
      ∀ q : StripModuli
        (prescribedArcChord (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) input.1 input.2)
        (prescribedArcChord (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) output.1 output.2),
        q.energy ≤ C*ε → ∃ other : Bool, input=(other,true) ∧ output=(other,false) := by
  obtain ⟨ε₀,hε₀,hclass⟩ :=
    exists_scaledTrine_linearEnergy_arc_classification D hH hK hinter hJ C
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε input output q
  induction q using Quotient.inductionOn with
  | h u =>
    intro hE
    obtain ⟨other,negative,a,ha⟩ := hclass ε hε _ _ u.val u.property hE
    exact ⟨other,prescribedStrip_endpoints_of_arc_translate (D.scaleHamiltonian ε) ε hε.1
      (scaleHamiltonian_trine_hamiltonian D hH ε) u.val other negative a ha⟩

/-- On each clean component, every sufficiently small-energy native translation
class is one of the two constructed classes for the actual prescribed datum. -/
theorem exists_scaledTrine_lowEnergy_arc_exhaustion
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian 1 x)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) :
    ∃ ε₀ > 0, ∀ ε (hε : ε ∈ Ioo (0 : ℝ) ε₀) (other : Bool),
      ∀ q : StripModuli
        (prescribedArcChord (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) other true)
        (prescribedArcChord (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) other false),
        q.energy ≤ C*ε → ∃ negative : Bool,
          q=prescribedArcClass (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε)
            (scaleHamiltonian_structure_on_intersection D ε hinter hJ)
            other negative hε.1 := by
  obtain ⟨ε₀,hε₀,hclass⟩ :=
    exists_scaledTrine_linearEnergy_arc_classification D hH hK hinter hJ C
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε other q
  induction q using Quotient.inductionOn with
  | h u =>
    intro hE
    obtain ⟨other',negative,a,ha⟩ :=
      hclass ε hε _ _ u.val u.property hE
    have hends := nativeStrip_endpoints_of_arc_translate ε hε.1 u.val other' negative a ha
    have hp : globalArcEndPoint other true=globalArcEndPoint other' true := hends.1 chordStart
    have hpair : (other,true)=(other',true) := globalArcEndPoint_injective hp
    have ho : other=other' := congrArg Prod.fst hpair
    subst other'
    exact ⟨negative,Quotient.sound ⟨a,ha⟩⟩

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)

/-- The actual native translation classes between the two endpoints whose
geometric energy is bounded by the stated linear threshold. -/
abbrev TrineLowEnergyModuli (C : ℝ) (other : Bool) :=
  {q : StripModuli (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false) // q.energy ≤ C*ε}

variable
  (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ globalTrine ∩ globalEquators,
    ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)

/-- Each displayed semicircle belongs to the actual energy-bounded quotient. -/
def prescribedLowEnergyArc (C : ℝ) (hC : 2≤C) (hε : 0<ε) (other negative : Bool) :
    TrineLowEnergyModuli D ε hH C other :=
  ⟨prescribedArcClass D ε hH hJ other negative hε,by
    rw [prescribedArcClass_energy]
    exact mul_le_mul_of_nonneg_right hC hε.le⟩

/-- The two elements of the energy-bounded quotient are distinct. -/
theorem prescribedLowEnergyArc_injective (C : ℝ) (hC : 2≤C) (hε : 0<ε) (other : Bool) :
    Function.Injective (prescribedLowEnergyArc D ε hH hJ C hC hε other) := by
  intro n m h
  exact prescribedArcClass_injective D ε hH hJ other hε (congrArg Subtype.val h)

/-- The canonical two-element map exhausts the actual native energy-bounded
quotient at every sufficiently small scale. -/
theorem exists_scaledTrine_lowEnergy_arc_bijective
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian 1 x)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) (hC : 2≤C) :
    ∃ ε₀ > 0, ∀ ε (hε : ε ∈ Ioo (0 : ℝ) ε₀) (other : Bool),
      Function.Bijective (prescribedLowEnergyArc (D.scaleHamiltonian ε) ε
        (scaleHamiltonian_trine_hamiltonian D hH ε)
        (scaleHamiltonian_structure_on_intersection D ε hinter hJ)
        C hC hε.1 other) := by
  obtain ⟨ε₀,hε₀,hexhaust⟩ := exists_scaledTrine_lowEnergy_arc_exhaustion D hH hK hinter hJ C
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε other
  refine ⟨prescribedLowEnergyArc_injective _ _ _ _ C hC hε.1 other,?_⟩
  intro q
  obtain ⟨negative,hn⟩ := hexhaust ε hε other q.val q.property
  exact ⟨negative,Subtype.ext hn.symm⟩

/-- The actual filtered native moduli are a two-element type. -/
theorem exists_scaledTrine_lowEnergy_moduli_equiv
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian 1 x)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) (hC : 2≤C) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ other : Bool,
      Nonempty (Bool ≃ TrineLowEnergyModuli (D.scaleHamiltonian ε) ε
        (scaleHamiltonian_trine_hamiltonian D hH ε) C other) := by
  obtain ⟨ε₀,hε₀,hbij⟩ := exists_scaledTrine_lowEnergy_arc_bijective D hH hK hinter hJ C hC
  exact ⟨ε₀,hε₀,fun ε hε other ↦ ⟨Equiv.ofBijective _ (hbij ε hε other)⟩⟩

/-- In particular, its ordinary finite cardinality is exactly two. -/
theorem exists_scaledTrine_lowEnergy_moduli_card
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian 1 x)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) (hC : 2≤C) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ other : Bool,
      Nat.card (TrineLowEnergyModuli (D.scaleHamiltonian ε) ε
        (scaleHamiltonian_trine_hamiltonian D hH ε) C other)=2 := by
  obtain ⟨ε₀,hε₀,hequiv⟩ := exists_scaledTrine_lowEnergy_moduli_equiv D hH hK hinter hJ C hC
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε other
  obtain ⟨e⟩ := hequiv ε hε other
  simpa only [Nat.card_eq_fintype_card,Fintype.card_bool] using (Nat.card_congr e).symm

end JainFirst.Pairwise.TrineAmbient
