# Raw source excerpts

Read-only snapshot root: `/Users/n.ulyanov/.codex/worktrees/proof-reduction-20261211-b3c/unit-vector-flows-lean`. No compile receipt is claimed.

## JainFirst/Floer/GraphDiscSliceNormalization.lean
SHA256 `8f6773da0552f92ea0490e52a9d65d6d21937be90a1aa284292209b7bdbbdb4e`

```text
33: /-- The two source vectors and their exact slice, attached to one
34: retained full operator. -/
35: structure GraphDiscSliceNormalization (A : X →L[ℝ] Y) where
36:   slice : X →L[ℝ] (ℝ × ℝ)
37:   orbit₀ : X
38:   orbit₁ : X
39:   kernel₀ : A orbit₀ = 0
40:   kernel₁ : A orbit₁ = 0
41:   slice₀ : slice orbit₀ = (1, 0)
42:   slice₁ : slice orbit₁ = (0, 1)
43: 
44: namespace GraphDiscSliceNormalization
45: 
46: variable {A : X →L[ℝ] Y} (N : GraphDiscSliceNormalization A)
47: 
48: /-- The retained slice has precisely the two prescribed source coordinates. -/
49: theorem slice_surjective : Surjective N.slice := by
50:   intro z
51:   refine ⟨z.1 • N.orbit₀ + z.2 • N.orbit₁, ?_⟩
52:   rw [map_add, map_smul, map_smul, N.slice₀, N.slice₁]
53:   exact Prod.ext (by simp) (by simp)
54: 
55: /-- Subtracting the exact source directions preserves the original
56: operator value and produces a point of the same slice kernel. -/
57: theorem recovery (x : X) : ∃ y : N.slice.ker, A y.val = A x := by
58:   let y := x - (N.slice x).1 • N.orbit₀ - (N.slice x).2 • N.orbit₁
59:   have hy : y ∈ N.slice.ker := by
60:     change N.slice y = 0
61:     simp only [y, map_sub, map_smul, N.slice₀, N.slice₁]
62:     exact Prod.ext (by simp) (by simp)
63:   refine ⟨⟨y, hy⟩, ?_⟩
64:   simp only [y, map_sub, map_smul, N.kernel₀, N.kernel₁, smul_zero, sub_zero]
```

```text
126: /-- Carry the same slice and same two vectors through the original
127: bounded source and target coordinate maps. -/
128: def conjugate (e : X' ≃L[ℝ] X) (f : Y ≃L[ℝ] Y') :
129:     GraphDiscSliceNormalization
130:       (f.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)) where
131:   slice := N.slice.comp e.toContinuousLinearMap
132:   orbit₀ := e.symm N.orbit₀
133:   orbit₁ := e.symm N.orbit₁
134:   kernel₀ := by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
135:     e.apply_symm_apply, N.kernel₀, map_zero]
136:   kernel₁ := by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
137:     e.apply_symm_apply, N.kernel₁, map_zero]
138:   slice₀ := by simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
139:     e.apply_symm_apply] using N.slice₀
140:   slice₁ := by simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
141:     e.apply_symm_apply] using N.slice₁
142: 
143: end GraphDiscSliceNormalization
```

## JainFirst/Floer/GraphDiscNativeMarkedSection.lean
SHA256 `52d1fc89ec98bb42f4205e2ca761fbd2d7ae320d6aae91f5f2d77d6714821dc6`

```text
48: /-- A constructed physical section whose retained marked slice charts
49: the original full-class conformal quotient with the same maps and mark. -/
50: structure GraphDiscNativeMarkedSection (P : ℂ → Submodule ℝ E)
51:     (J : SmoothAlmostComplexStructure I M) {support : Set M} {B : DiscClass support}
52:     (u₀ : MarkedDisc (L := support) J 1 B) (k : ℤ)
53:     extends GraphDiscPhysicalSlicedSection (p := p) P J u₀.map.val.toFun support k where
54:   reference_mark : u₀.mark 0 = ⟨1, by simp [discBoundary]⟩
55:   zeroChart : OpenPartialHomeomorph
56:     {x : normalization.slice.ker // residual x.val = 0} (DiscModuli J 1 B)
57:   zeroChart_source : zeroChart.source = {x | x.val.val ∈ U}
58:   zeroChart_at_zero : zeroChart ⟨0, residual_zero⟩ = Quotient.mk _ u₀
59:   zeroChart_physical : ∀ x ∈ zeroChart.source,
60:     ∃ u : MarkedDisc (L := support) J 1 B,
61:       u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
62:       EqOn u.map.val.toFun (map x.val.val) closedDisc ∧ zeroChart x = Quotient.mk _ u
```

## JainFirst/NativeInterface/V2/DiscEndpoints.lean
SHA256 `1bf37065029f7f71d1e76c1a14e72a1a2251798eda16f0c9feb6faf5d06f3f48`

```text
51: /-- Endpoint evaluation regularity, with source, CR derivative, automorphisms and
52: trace evaluation all bound to the actual representative of every native fibre point. -/
53: @[no_expose] def DiscEndpointAcceptance (p : L) (exponent : ℝ≥0∞)
54:     [Fact (1 ≤ exponent)] : Prop :=
55:   brane.support = L ∧ AdmissibleExponent exponent ∧
56:     ∀ v : Floer.MaslovTwoEvaluationFiber J μ p,
57:       ∃ u : Floer.MarkedDisc J 1 v.1.val,
58:         (Quotient.mk _ u : Floer.DiscModuli J 1 v.1.val) = v.2.val ∧
59:         u.mark 0 = ⟨1, by simp [Floer.discBoundary]⟩ ∧
60:       ∃ planes : ℂ → Submodule ℝ E,
61:       let W := SurfaceW1p compactDiscNorm Floer.closedDisc Floer.openDisc
62:         (fun _ : Unit ↦ Floer.discBoundary) (fun _ ↦ planes) exponent
63:       ∃ (U core : Set W) (map : W → ℂ → M)
64:         (frame : ∀ q w, TangentSpace I (map q w) ≃L[ℝ] E)
65:         (f : W → Lp E exponent (surfaceMeasure compactDiscNorm Floer.openDisc))
66:         (slice : W →L[ℝ] ℝ × ℝ) (orbit₀ orbit₁ : W),
67:         IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
68:         map 0 = u.map.val.toFun ∧ ContDiffOn ℝ ∞ f U ∧ f 0 = 0 ∧
69:         TubularChartRealization (I := I) Floer.closedDisc
70:           (surfaceMeasure compactDiscNorm Floer.openDisc) exponent
71:           (surfaceJet compactDiscNorm Floer.closedDisc) (ContinuousLinearMap.id ℝ _)
72:           W.subtypeL (fun _ ↦ (0 : Fin 0 → ℝ)) U core map ∧
73:         (∀ q ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (map q) Floer.closedDisc ∧
74:           (f q : ℂ → E) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
75:             (fun w ↦ frame q w (mfderivWithin 𝓘(ℝ, ℂ) I (map q) Floer.closedDisc w
76:               ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm Complex.I) -
77:               J (map q w) (mfderivWithin 𝓘(ℝ, ℂ) I (map q) Floer.closedDisc w
78:                 ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm 1))))) ∧
79:         (∀ q ∈ core, ∀ w ∈ Floer.discBoundary, ∀ z,
80:           frame q w z ∈ planes w ↔ brane.TangentAt (map q w) z) ∧
81:         (∀ q ∈ core, ∀ (ξ : ℂ → E) (x : W),
82:           ContDiffOn ℝ ∞ ξ Floer.closedDisc →
83:           (x.val : ℂ → E × E × E) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
84:             surfaceJet compactDiscNorm Floer.closedDisc ξ →
85:           ∀ w ∈ Floer.closedDisc, HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ map (q + t • x) w) 0
86:             ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame q w).symm (ξ w)))) ∧
87:         (∃ C : ℝ, 0 < C ∧ ∀ q ∈ U, ∀ w ∈ Floer.closedDisc, ∀ z,
88:           ‖frame q w z‖ ≤ C * ‖tangentSpaceCastModel I (map q w) z‖ ∧
89:             ‖tangentSpaceCastModel I (map q w) z‖ ≤ C * ‖frame q w z‖) ∧
90:         (orbit₀.val : ℂ → E × E × E) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
91:           surfaceJet compactDiscNorm Floer.closedDisc
92:             (fun w ↦ frame 0 w (mfderivWithin 𝓘(ℝ, ℂ) I (map 0) Floer.closedDisc w
93:               ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm (1 - w ^ 2)))) ∧
94:         (orbit₁.val : ℂ → E × E × E) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
95:           surfaceJet compactDiscNorm Floer.closedDisc
96:             (fun w ↦ frame 0 w (mfderivWithin 𝓘(ℝ, ℂ) I (map 0) Floer.closedDisc w
97:               ((tangentSpaceCastModel 𝓘(ℝ, ℂ) w).symm (Complex.I * (1 - w) ^ 2)))) ∧
98:         slice orbit₀ = (1, 0) ∧ slice orbit₁ = (0, 1) ∧
99:         (∃ e : OpenPartialHomeomorph {q : slice.ker // f q.val = 0}
100:           (Floer.DiscModuli J 1 v.1.val),
```

## JainFirst/Unconditional/DiscRightInverse/DiscChart.lean
SHA256 `7e753530ef6289c8a28ca5ac5385b1c66bf3fb7645e95531b039a0904ef3fda4`

```text
61: /-- ONE choice of the witnesses of the published intrinsic endpoint section of the fibre element
62: `a`, read in the brane `brane`, at the exponent `q`. -/
63: structure DiscFaceChart (brane : BraneData I M) (J : SmoothAlmostComplexStructure I M)
64:     {L : Set M} {μL : DiscClass L → ℤ} {p₀ : L} (a : MaslovTwoEvaluationFiber J μL p₀)
65:     (q : ℝ≥0∞) [Fact (1 ≤ q)] where
66:   /-- The representative of the quotient point of `a`. -/
67:   disc : MarkedDisc (L := L) J 1 a.1.val
68:   quotient : (Quotient.mk _ disc : DiscModuli J 1 a.1.val) = a.2.val
69:   mark : disc.mark 0 = ⟨1, by simp [discBoundary]⟩
70:   /-- The boundary planes of the completed source. -/
71:   planes : ℂ → Submodule ℝ E
72:   /-- The retained physical marked section of full index `dim L + 2`. -/
73:   marked : GraphDiscNativeMarkedSection (p := q) planes J disc
74:     ((Module.finrank ℝ brane.modelSpace : ℤ) + 2)
75:   /-- The intrinsic marked evaluation in the brane chart, on the slice kernel. -/
76:   evaluation : GraphDiscNativeEvaluation (X := marked.normalization.slice.ker)
77:     brane.model brane.embedding (Subtype.val ⁻¹' marked.U) (fun x z ↦ marked.map x.val z)
78:     (marked.linearization.comp marked.normalization.slice.ker.subtypeL)
79:   /-- The physical endpoint clauses of the same section. -/
80:   geometry : GraphDiscEndpointGeometry brane marked.toGraphDiscSection
81: 
82: namespace DiscFaceChart
83: 
84: variable {brane : BraneData I M} {J : SmoothAlmostComplexStructure I M}
85:   {L : Set M} {μL : DiscClass L → ℤ} {p₀ : L} {a : MaslovTwoEvaluationFiber J μL p₀}
86:   {q : ℝ≥0∞} [Fact (1 ≤ q)] (c : DiscFaceChart brane J a q)
87: 
88: /-- The source of the disc operator: the kernel of the retained slice (the marked slice). -/
89: abbrev source : Submodule ℝ (RealCompactDiscW1p (p := q) c.planes) :=
90:   c.marked.normalization.slice.ker
91: 
```

## JainFirst/Unconditional/DiscRightInverse/Coherence.lean
SHA256 `af2f54ee8de784cb8bfb745ac84d7ad8895158c6a9322b1cae03f32597412d85`

```text
10: # Coherence of the three scopes of the nodal inverses (lane `disc_right_inverse`, part 2)
11: 
12: Facts found by the statement referee of part 2 (`research/agents/disc_right_inverse/referee2/
13: Check.lean`), ported into the lane.
14: 
15: * `stripValueReader_unique`: the value reader of the weighted completion is canonical — every
16:   continuous linear reader that agrees with every smooth field whose weighted jet is the element IS
17:   `stripValueReader`; the `Classical.choose` in its definition plays no role.
18: * `trineStationaryChart_indep`: the stationary chart chosen for a chord of the local trine datum
19:   depends only on the datum, the weight and the chord — not on the end-gap function or on the proof
20:   of the pair acceptance.
21: * `TrineFaceChart.exists_reparametrization_fibreRepresentative`: a trine disc chart satisfies the
22:   published `DiscEndpointChart` of its own representative, which lies in the quotient class of the
23:   fibre element and differs from the representative `fibreRepresentative b` of the published
24:   preglue by a disc automorphism. Nothing is transported along it.
25: * `lowerNodeEvaluation_eq_lowerChartNodeEvaluation`, `upperNodeEvaluation_eq_upperChartNodeEvaluation`:
26:   at a proper stage the node evaluation of part 1 (through the tube of the retained section) IS the
```

```text
96: /-- **The representative of a trine disc chart.** The chart is one choice of the witnesses of the
97: published `DiscEndpointChart` of its own representative; that representative lies in the quotient
98: class of the fibre element and is related to the representative `fibreRepresentative b` of the
99: published preglue by a disc automorphism that carries the mark to the mark. -/
100: theorem TrineFaceChart.exists_reparametrization_fibreRepresentative
101:     {x : HamiltonianChord (F.data aL) globalTrine globalEquators}
102:     {upper : Bool} {b : TrineFaceFibre F aL x upper} (c : TrineFaceChart F aL b) :
103:     DiscEndpointChart (trineArcBrane upper) triangleProductStructure c.disc
104:         (sideChordPoint x upper) discExponent ∧
105:       (Quotient.mk _ c.disc : DiscModuli triangleProductStructure 1 b.1.val) = b.2.val ∧
106:       ∃ f : DiscAutomorphism,
107:         EqOn c.disc.map.val ((fibreRepresentative b).map.val ∘ f.toFun) Floer.closedDisc ∧
108:           f.toFun (c.disc.mark 0) = (fibreRepresentative b).mark 0 := by
109:   refine ⟨discEndpointChart_iff.2 ⟨c.data⟩, c.quotient, ?_⟩
110:   have h : (Quotient.mk _ c.disc : DiscModuli triangleProductStructure 1 b.1.val) =
111:       Quotient.mk _ (fibreRepresentative b) :=
112:     c.quotient.trans (fibreRepresentative_quotient b).symm
113:   obtain ⟨f, hf, hm⟩ := Quotient.exact h
114:   exact ⟨f, hf, hm 0⟩
```

## JainFirst/Unconditional/Gluing/SliceCoverage.lean
SHA256 `597b6bd505801b09c3f7c950e7dc71c66a8eeb9bc19b2f2a87d7ecd569f807ec`

```text
49: /-- The right inverse adapted to a slice: `(1 - e ℓ) Q`. -/
50: def sliceRightInverse (Q : Y →L[ℝ] W) (ℓ : W →L[ℝ] G) (e : G →L[ℝ] W) : Y →L[ℝ] W :=
51:   (ContinuousLinearMap.id ℝ W - e.comp ℓ).comp Q
52: 
53: /-- **Slice = right-inverse range.** If `D Q = 1`, `D e = 0`, `ℓ e = 1` and `e ℓ = 1` on `ker D`,
54: then `(1 - e ℓ) Q` is a right inverse of `D`, its range is exactly `ker ℓ`, and its norm is at
55: most `(1 + ‖e‖ ‖ℓ‖) ‖Q‖`. -/
56: theorem sliceRightInverse_spec (D : W →L[ℝ] Y) (Q : Y →L[ℝ] W) (ℓ : W →L[ℝ] G)
57:     (e : G →L[ℝ] W) (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y) (hDe : D.comp e = 0)
58:     (hℓe : ℓ.comp e = ContinuousLinearMap.id ℝ G) (hker : ∀ k, D k = 0 → e (ℓ k) = k) :
59:     D.comp (sliceRightInverse Q ℓ e) = ContinuousLinearMap.id ℝ Y ∧
60:       (∀ x, x ∈ (sliceRightInverse Q ℓ e).range ↔ ℓ x = 0) ∧
61:       ‖sliceRightInverse Q ℓ e‖ ≤ (1 + ‖e‖ * ‖ℓ‖) * ‖Q‖ := by
```

```text
90: /-- **The kernel frame from index two.** If `ker D` has dimension two, `e : ℝ² → W` maps into
91: `ker D` and `ℓ e = 1`, then `e ℓ = 1` on `ker D`. -/
92: theorem eq_of_ker_of_finrank_two (D : W →L[ℝ] Y) (ℓ : W →L[ℝ] (Fin 2 → ℝ))
93:     (e : (Fin 2 → ℝ) →L[ℝ] W) (hDe : D.comp e = 0)
94:     (hℓe : ℓ.comp e = ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
95:     (hdim : Module.finrank ℝ (LinearMap.ker D.toLinearMap) = 2) :
96:     ∀ k, D k = 0 → e (ℓ k) = k := by
```

## JainFirst/Native/NativeDiscFacePreglueCutoff.lean
SHA256 `b95cbb76c7dd613d6899cfc25611e653459564e4963e2f5ff0fbb36669d3581d`

```text
143: /-- The physical point which reads the original disc at scale `ε`. -/
144: def rescaledPoint (upper : Bool) (node ε : ℝ) (z : ℂ) : ℝ × ℝ :=
145:   if upper then (node - ε * z.re, 1 - ε * z.im) else (node + ε * z.re, ε * z.im)
146: 
147: theorem sideCoordinate_rescaledPoint (upper : Bool) (node ε : ℝ) (z : ℂ) :
148:     sideCoordinate upper node (rescaledPoint upper node ε z) = (ε : ℂ) * z := by
149:   apply Complex.ext <;> cases upper <;>
150:     simp [sideCoordinate, rescaledPoint]
151: 
152: /-- On its core the very same map reads the original Cayley disc exactly. -/
153: theorem discCoordinate_rescaled_core (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
154:     (z : ℂ) (hcore : ‖(ε : ℂ) * z‖ ≤ 1 / 8) :
155:     discCoordinate upper node ε (rescaledPoint upper node ε z) = standardCayley z := by
156:   unfold discCoordinate
157:   rw [sideCoordinate_rescaledPoint]
158:   exact cutoffCayley_rescale_core insertionCutoff hε z (insertionCutoff_one hcore)
```

## JainFirst/Pairwise/NativeOrdinaryPhysicalPhaseSlicesAllStages.lean
SHA256 `36fadc754998fb1dbf1a54fe95e696cb6317ac451097b5ae801957c6208fa9eb`

```text
80: theorem phaseMap_surjective (b : B) (R : Ici S.start) (hR : C.neck ≤ R.val) :
81:     Surjective (C.phaseMap b R) :=
82:   (C.member b).phaseMap_surjective (ray b R) ((C.member_neck b).trans hR)
83: 
84: theorem independent (b : B) (R : Ici S.start) (hR : C.neck ≤ R.val) :
85:     LinearIndependent ℝ ![C.left_functional b R,C.right_functional b R] ∧
86:       IsClosed (C.slice b R : Set (StripW1p δ (literalPlanes (W b) (ray b R)) 4)) ∧
87:       Module.finrank ℝ (StripW1p δ (literalPlanes (W b) (ray b R)) 4 ⧸ C.slice b R) = 2 :=
88:   (C.member b).independent (ray b R) ((C.member_neck b).trans hR)
89: 
90: /-- Both exact physical phase identities hold for every state in the
91: original coordinate region, including all of each individual tube radius. -/
92: theorem left_pullback (b : B) (R : Ici S.start) (hR : C.neck ≤ R.val)
93:     (x : StripW1p δ (literalPlanes (W b) (ray b R)) 4)
94:     (hx : x ∈ ((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.region) :
95:     shiftedPhysicalMap R.val (((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.map x)
96:         ∈ (C.member b).left_domain ∧
97:       (C.member b).left_phase (shiftedPhysicalMap R.val
98:         (((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.map x)) =
99:           C.left_functional b R x :=
100:   (C.member b).left_pullback (ray b R) ((C.member_neck b).trans hR) x hx
101: 
102: theorem right_pullback (b : B) (R : Ici S.start) (hR : C.neck ≤ R.val)
103:     (x : StripW1p δ (literalPlanes (W b) (ray b R)) 4)
104:     (hx : x ∈ ((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.region) :
105:     shiftedPhysicalMap (-R.val) (((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.map x)
106:         ∈ (C.member b).right_domain ∧
107:       (C.member b).right_phase (shiftedPhysicalMap (-R.val)
108:         (((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.map x)) =
109:           C.right_functional b R x :=
```

## JainFirst/Unconditional/ContinuationPhaseNormalization/PhaseReturn.lean
SHA256 `5477cafab33b16faa95bbdf8493fb02b7b32c11da83ac4960d33852fc1e12980`

```text
26: /-- Compact-open convergence and the original normalized phase produce small
27: returns on the same sequence, with the original phase domain retained. -/
28: theorem exists_small_returns_of_normalized_phase
29:     {M : Type} [TopologicalSpace M]
30:     (domain : Set C(Point, M)) (hDomain : IsOpen domain)
31:     (phase : C(Point, M) → ℝ) (hPhase : ContinuousOn phase domain)
32:     (u : C(Point, M)) (hu : u ∈ domain) (hzero : phase u = 0)
33:     (hderiv : HasDerivAt (fun r : ℝ ↦ phase (physicalTranslate (-r) u)) 1 0)
34:     (m : ℕ → C(Point, M)) (hm : Tendsto m atTop (𝓝 u)) :
35:     ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
36:       ∀ᶠ n in atTop, physicalTranslate (q n) (m n) ∈ domain ∧
37:         phase (physicalTranslate (q n) (m n)) = 0 := by
```

## JainFirst/Unconditional/ContinuationPhaseNormalization/SequenceRoots.lean
SHA256 `b08d10cac57d67e0a61c9a59439241613061e8caa027bd6469a0cc68b387fe48`

```text
56: /-- Local continuity of the same scalar phase and its normalized derivative
57: at the original centre give vanishing roots on the entire supplied sequence.
58: There is no change of sequence, phase or limiting centre. -/
59: theorem exists_roots_tendsto_zero_of_local_continuity
60:     {Y : Type} [TopologicalSpace Y] (F : ℝ → Y → ℝ)
61:     {U : Set (ℝ × Y)} (hU : IsOpen U) {y₀ : Y} (hCentre : (0, y₀) ∈ U)
62:     (hF : ContinuousOn (uncurry F) U)
63:     (hzero : F 0 y₀ = 0) (hderiv : HasDerivAt (fun r ↦ F r y₀) 1 0)
64:     (m : ℕ → Y) (hm : Tendsto m atTop (𝓝 y₀)) :
65:     ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
66:       ∀ᶠ n in atTop, (q n, m n) ∈ U ∧ F (q n) (m n) = 0 := by
```

## blueprint/evidence/proof-reduction-7cbd/disc-corrections-review.md
SHA256 `be0674095782a30c776e484a8ea5c8e1a5be3e70e1196afaaca3012ba07d93be`

```text
9: Keep the same selected geometric data S = F.data a_L, original finite assignment of attaching points, original epsilon-scale family W, original normalized kernel K_epsilon, original positive radii and original bounds. Use the actual equation W.trineMeasured, source FaceConformalW1p and Lp target with its faceConformalMeasure. Do not replace these with an unweighted norm or a newly selected inverse.
10: 
11: The inverse producer supplies the inverse of D_epsilon restricted to K_epsilon with common bound M, where D is the actual fderiv of the original equation at zero. Include this inverse into E_epsilon to form Q_epsilon. Then DQ = id and range Q = K_epsilon. The original two physical normalizations form Lambda_epsilon : E_epsilon -> R², with K_epsilon = ker Lambda_epsilon, continuously under the prescribed source identifications.
```

```text
37: ## Rejected naive use of the physical R² normalizations
38: 
39: Newton.continuousAt_symm_sliceZero requires a surjective finite-dimensional normalization when using the projection argument directly. The original inverse contract gives DQ = id and range Q = ker Lambda, but does not state that the physical Lambda : E -> R² is onto. Its two functionals could be dependent. Therefore a direct invocation requiring physical surjectivity is rejected, and adding that hypothesis would strengthen the contract.
40: 
41: Continuity of the kernel alone is not being silently substituted for a constructed projection. The following explicit auxiliary normalization removes the gap.
42: 
43: ## Finite-dimensional auxiliary block
44: 
45: Work in fixed base coordinates X = E_a, Y = F_a. Define
46: Dhat_epsilon = h_epsilon^{-1} D_epsilon g_epsilon,
47: Qhat_epsilon = g_epsilon^{-1} Q_epsilon h_epsilon,
48: Lambdahat_epsilon = Lambda_epsilon g_epsilon.
49: Then Dhat Qhat = id and range Qhat = ker Lambdahat.
50: 
51: Let Z = ker Dhat_a. The restriction of Lambdahat_a to Z is injective: if z is in both kernels, range Qhat = ker Lambdahat gives z = Qhat y and Dhat z = y = 0. Hence Z injects linearly into R² and is finite-dimensional. Choose a linear left inverse ell : R² -> Z of that restriction. It is continuous because its domain is finite-dimensional.
52: 
53: Define
54: B_epsilon : X -> Y × Z,
55: B_epsilon x = (Dhat_epsilon x, ell(Lambdahat_epsilon x)).
56: At the base, its continuous inverse is
57: (y,k) -> Qhat_a y + k.
58: 
59: The first composition is immediate from Dhat Qhat = id, Lambdahat Qhat = 0, Dhat k = 0 and ell(Lambdahat k) = k. For the other, decompose x as Qhat_a Dhat_a x + (x - Qhat_a Dhat_a x). The latter term lies in Z and has the same Lambdahat value as x, proving the inverse identity.
60: 
61: The original C1 equation continuity at zero makes Dhat_epsilon continuous in operator norm there. Original normalization continuity makes Lambdahat_epsilon continuous. Thus B_epsilon -> B_a in operator norm. The existing openness/Neumann inverse API makes B_epsilon invertible nearby. No continuity of the originally supplied Q_epsilon is assumed.
62: 
63: Set the auxiliary normalization Lambda'_epsilon = ell ∘ Lambdahat_epsilon : X -> Z. It is onto nearby, since the second component of B_epsilon^{-1}(0,k) maps to k.
64: 
65: Its kernel is exactly range Qhat_epsilon. One inclusion follows from Lambdahat Qhat = 0. Conversely, if Lambda'_epsilon x = 0, then
66: B_epsilon x = (Dhat_epsilon x,0)
67:              = B_epsilon(Qhat_epsilon Dhat_epsilon x);
68: injectivity of B_epsilon gives x = Qhat_epsilon Dhat_epsilon x.
69: 
70: Thus this auxiliary finite-dimensional surjective functional describes the same original physical slice, even if the two original physical functionals are dependent. In the zero-dimensional case Z = 0 the same argument applies.
```

```text
86: The required proof is an application of existing finite-dimensional algebra and Banach inverse continuity: FiniteDimensional.of_injective, a linear left inverse for an injection, continuity of finite-domain linear maps, and the already used Neumann/openness inverse API (including Units.oneSub / Units.isOpen / NormedRing.inverse_continuousAt as applicable to the pinned source). The substantive new display consists of the two inverse compositions and the two kernel inclusions, followed by the accepted Newton continuity theorem.
87: 
88: This is not a new analytic estimate, a geometric kernel construction, physical-normalization surjectivity, or a changing-Sobolev-space theory. Some Lean packaging and algebraic substitutions remain; this review does not manufacture a compiled wrapper receipt. Under the blueprint's mathematical-action granularity it does not create a replacement Open action. The original inverse/normalization producer remains Open with its full original contract.
```
