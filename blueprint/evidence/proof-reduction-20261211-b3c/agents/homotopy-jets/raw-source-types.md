## JainFirst/Unconditional/ContinuationHomotopySmallEnergy/CompactFamilyStructure.lean

SHA256 4188a9fcc644df4c70e2c608bd05d3a3e6fc545efc4f3f9dceb8856c8814a1c4

```lean
41: the standard complex structure, and has no coupling to the physical tangent. -/
42: def frozenFamilyStructure
43:     (J : ContMDiffAlmostComplexStructureFamily I M Ib R2 ⊤) :
44:     SmoothAlmostComplexStructure Ip (R2 × M) :=
45:   physicalGraphACS ((AlmostComplexStructure.product ℝ).constSmooth) J
46:     (fun p ↦ (0 : TangentSpace I p.2))
47:     ((contMDiff_zeroSection (IB := I) (n := ∞) ℝ (TangentSpace I)).comp contMDiff_snd)
48: 
49: theorem frozenFamilyStructure_apply
50:     (J : ContMDiffAlmostComplexStructureFamily I M Ib R2 ⊤)
51:     (p : R2 × M) (a : R2) (v : TangentSpace I p.2) :
52:     frozenFamilyStructure J p (a,v) =
53:       ((-a.2,a.1), J.tangentEndomorphism p v) := by
54:   change physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
55:     J (fun p ↦ (0 : TangentSpace I p.2)) p (a,v) = _
56:   rw [physicalGraphEndomorphism_apply]
57:   simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
58:     smul_zero, sub_zero, add_zero]
59: 
60: /-- The auxiliary coordinate is constant, including at the boundary. -/
61: def frozenFamilyLift (a : ℝ) (u : R2 → M) : R2 → R2 × M :=
62:   fun z ↦ ((a,0),u z)
63: 
64: omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
65: theorem frozenFamilyLift_smooth_on {u : R2 → M} {S : Set R2} {n : ℕ∞ω}
66:     (hu : ContMDiffOn Ib I n u S) (a : ℝ) :
67:     ContMDiffOn Ib Ip n (frozenFamilyLift a u) S :=
68:   contMDiffOn_const.prodMk hu
69: 
70: omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
71: theorem frozenFamilyLift_mfderiv {u : R2 → M} {z : R2}
72:     (hu : MDifferentiableAt Ib I u z) (a : ℝ) (v : R2) :
73:     mfderiv Ib Ip (frozenFamilyLift a u) z v = (0,mfderiv Ib I u z v) := by
74:   change mfderiv Ib Ip (fun q ↦ ((a,0),u q)) z v = _
75:   rw [mfderiv_prodMk mdifferentiableAt_const hu, mfderiv_const]
76:   rfl
77: 
78: /-- Holomorphicity for a frozen original member is exactly the equation
79: needed by the single product structure. -/
80: theorem frozenFamilyLift_holomorphic
81:     (J : ContMDiffAlmostComplexStructureFamily I M Ib R2 ⊤)
82:     {u : R2 → M} {z : R2} (hu : MDifferentiableAt Ib I u z) (a : ℝ)
83:     (he : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
84:       (J.almostComplexStructureAt ((a,0),u z)) (mfderiv Ib I u z).toLinearMap) :
85:     IsComplexLinearMap (AlmostComplexStructure.product ℝ)
86:       ((frozenFamilyStructure J).almostComplexStructureAt (frozenFamilyLift a u z))
87:       (mfderiv Ib Ip (frozenFamilyLift a u) z).toLinearMap := by
88:   rw [isComplexLinearMap_stdComplexLine_iff] at he ⊢
89:   simp only [ContinuousLinearMap.coe_coe,
90:     SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at he ⊢
91:   erw [frozenFamilyLift_mfderiv hu, frozenFamilyLift_mfderiv hu]
92:   refine Eq.trans ?_
93:     (frozenFamilyStructure_apply J ((a,0),u z) (0 : R2)
94:       (mfderiv Ib I u z stdComplexLineReal)).symm
95:   refine Prod.ext (Prod.ext (neg_zero).symm rfl) ?_
96:   simp only [ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap,
97:     ContinuousLinearMap.coe_coe] at he
98:   dsimp only [verticalTangentBundle, Bundle.Pullback, ContMDiffMap.snd] at he
99:   simp only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
100:     ContMDiffMap.coeFn_mk, ContinuousLinearMap.coe_coe] at he ⊢
101:   exact he
102: 
103: omit [FiniteDimensional ℝ E] in
```

```lean
134:       apply hv
135:       exact Prod.ext hz h
136:     have hpp : 0 < v.1.1 * v.1.1 - v.1.2 * -v.1.2 := by
137:       by_cases h1 : v.1.1 = 0
138:       · have h2 : v.1.2 ≠ 0 := fun h2 ↦ hn (Prod.ext h1 h2)
139:         nlinarith [sq_pos_of_ne_zero h2]
140:       · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg v.1.2]
141:     simp only [h, SmoothBundleForm.eval₂_zero_left, add_zero, one_mul]
142:     exact hpp
143:   · have ht' := ht v.2 h
144:     simpa only [one_mul] using add_pos_of_nonneg_of_pos hp ht'
145: 
146: end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
```

## JainFirst/Unconditional/ContinuationHomotopySmallEnergy/GaugeFamily.lean

SHA256 da1ba8aab85db86ed2cea959034759b943e25a8ca3a6bb52d530edb17cff60be

```lean
65: 
66: /-- The literal original fibre shear over the unchanged source point. -/
67: def parameterGauge (a : ℝ) : (R2 × M) ≃ₘ^∞⟮Ig, Ig⟯ (R2 × M) where
68:   toFun p := (p.1, planarGaugeMotion W (κ (a, p.1)) p.2)
69:   invFun p := (p.1, planarGaugeMotion W (-κ (a, p.1)) p.2)
70:   left_inv p := by
71:     apply Prod.ext
72:     · rfl
73:     · change planarGaugeMotion W (-κ (a, p.1))
74:         (planarGaugeMotion W (κ (a, p.1)) p.2) = p.2
75:       rw [planarGaugeMotion_add, neg_add_cancel, planarGaugeMotion_zero]
76:   right_inv p := by
77:     apply Prod.ext
78:     · rfl
79:     · change planarGaugeMotion W (κ (a, p.1))
80:         (planarGaugeMotion W (-κ (a, p.1)) p.2) = p.2
81:       rw [planarGaugeMotion_add, add_neg_cancel, planarGaugeMotion_zero]
82:   contMDiff_toFun := contMDiff_fst.prodMk
83:     ((parameterFibreMap_smooth W κ hκ).comp (contMDiff_const.prodMk contMDiff_id))
84:   contMDiff_invFun := contMDiff_fst.prodMk
85:     ((parameterFibreMap_smooth W (fun q ↦ -κ q) hκ.neg).comp
86:       (contMDiff_const.prodMk contMDiff_id))
87: 
88: theorem parameterGauge_jointSmooth :
89:     ContMDiff ((Ia).prod Ig) Ig ∞
90:       (fun p : ℝ × (R2 × M) ↦ parameterGauge W κ hκ p.1 p.2) :=
91:   (contMDiff_fst.comp contMDiff_snd).prodMk (parameterFibreMap_smooth W κ hκ)
92: 
93: theorem parameterGauge_inverse_jointSmooth :
94:     ContMDiff ((Ia).prod Ig) Ig ∞
95:       (fun p : ℝ × (R2 × M) ↦ (parameterGauge W κ hκ p.1).symm p.2) :=
96:   (contMDiff_fst.comp contMDiff_snd).prodMk
97:     (parameterFibreMap_smooth W (fun q ↦ -κ q) hκ.neg)
```

```lean
130: 
131: /-- Pull back the same physical graph structure by its actual clock. -/
132: def parameterGaugedStructure (hf : (form).IsNondegenerate)
133:     (D : SmoothFamily form) (a : ℝ) : SmoothAlmostComplexStructure Ig (R2 × M) :=
134:   SmoothAlmostComplexStructure.pullback (parameterGauge W κ hκ a)
135:     (continuationPhysicalGraphACS hf (D.data a))
136: 
137: theorem parameterGaugedStructure_jointSmooth (hf : (form).IsNondegenerate)
138:     (D : SmoothFamily form) :
139:     ContMDiff ((Ia).prod Ig) ((Ig).prod 𝓘(ℝ, (R2 × Fibre) →L[ℝ] (R2 × Fibre))) ∞
140:       (fun p : ℝ × (R2 × M) ↦ TotalSpace.mk' ((R2 × Fibre) →L[ℝ] (R2 × Fibre))
141:         (E := fun q : R2 × M ↦ TangentSpace Ig q →L[ℝ] TangentSpace Ig q) p.2
142:         ((parameterGaugedStructure W κ hκ hf D p.1).toEndomorphism p.2)) := by
143:   exact SmoothAlmostComplexStructure.contMDiff_pullback_family_of_contMDiff
144:     (IQ := Ia) («I» := Ig) (I' := Ig)
145:     (h := parameterGauge (F := F) W κ hκ)
```

```lean
150: 
151: /-- The source block is unchanged, with the original standard rotation. -/
152: theorem parameterGaugedStructure_horizontal (hf : (form).IsNondegenerate)
153:     (D : SmoothFamily form) (a : ℝ) (p : R2 × M) (v : TangentSpace Ig p) :
154:     (parameterGaugedStructure W κ hκ hf D a p v).1 = (-v.1.2, v.1.1) := by
155:   let G := parameterGauge (F := F) W κ hκ a
156:   let Jp := continuationPhysicalGraphACS hf (D.data a)
157:   let Jg := parameterGaugedStructure W κ hκ hf D a
158:   have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply G Jp p v
159:   change mfderiv Ig Ig G p (Jg p v) = Jp (G p) (mfderiv Ig Ig G p v) at h
160:   have h₁ := congrArg Prod.fst h
161:   change (mfderiv Ig Ig G p (Jg p v)).1 =
162:     (Jp (G p) (mfderiv Ig Ig G p v)).1 at h₁
163:   have hJ (q : R2 × M) (b : R2) (w : TangentSpace I q.2) :
164:       (Jp q (b,w)).1 = (-b.2, b.1) := by
165:     change (physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
166:       (D.data a).complexStructure _ q (b,w)).1 = _
167:     rw [physicalGraphEndomorphism_apply, AlmostComplexStructure.constSmooth_apply,
168:       AlmostComplexStructure.product_apply]
169:   have he (k : TangentSpace Ig (G p)) : (Jp (G p) k).1 = (-k.1.2,k.1.1) :=
170:     hJ (G p) k.1 k.2
171:   rw [parameterGauge_mfderiv_first, he, parameterGauge_mfderiv_first] at h₁
172:   exact h₁
173: 
174: /-- Positivity of the native vertical form is unchanged by the actual
175: spatial derivative of the shear, for every real parameter. -/
176: theorem parameterGaugedStructure_vertical_tame (hf : (form).IsNondegenerate)
177:     (D : SmoothFamily form) (a : ℝ) (p : R2 × M)
178:     (v : TangentSpace I p.2) (hv : v ≠ 0) :
179:     0 < (form).eval₂ p.2 v (parameterGaugedStructure W κ hκ hf D a p (0,v)).2 := by
180:   let G := parameterGauge (F := F) W κ hκ a
181:   let Jp := continuationPhysicalGraphACS hf (D.data a)
182:   let Jg := parameterGaugedStructure W κ hκ hf D a
183:   let r := κ (a, p.1)
```

```lean
217: /-- The literal original gauged graph family in the compact-family
218: interface; the imaginary auxiliary parameter is unused. -/
219: def gaugedGraphFamily (hf : (form).IsNondegenerate) (D : SmoothFamily form) :
220:     ContMDiffAlmostComplexStructureFamily Ig (R2 × M) Ib R2 ⊤ :=
221:   ContMDiffAlmostComplexStructureFamily.ofContMDiff
222:     (fun p ↦ (parameterGaugedStructure W κ hκ hf D p.1.1).toEndomorphism p.2)
223:     ((parameterGaugedStructure_jointSmooth W κ hκ hf D).comp
224:       ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
225:     (by intro p v; exact (parameterGaugedStructure W κ hκ hf D p.1.1).apply_apply p.2 v)
226: 
227: theorem gaugedGraphFamily_apply (hf : (form).IsNondegenerate) (D : SmoothFamily form)
228:     (p : R2 × (R2 × M)) (v : TangentSpace Ig p.2) :
229:     (gaugedGraphFamily W κ hκ hf D).tangentEndomorphism p v =
230:       parameterGaugedStructure W κ hκ hf D p.1.1 p.2 v := by
231:   rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
232:   change ((gaugedGraphFamily W κ hκ hf D).toEndomorphism p) v = _
233:   rw [show (gaugedGraphFamily W κ hκ hf D).toEndomorphism p =
234:       (parameterGaugedStructure W κ hκ hf D p.1.1).toEndomorphism p.2 from
235:     ContMDiffAlmostComplexStructureFamily.ofContMDiff_toEndomorphism_apply _ _ _ p]
236:   rfl
237: 
238: end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
```

## JainFirst/Unconditional/ContinuationHomotopySmallEnergy/RawGraph.lean

SHA256 63e2e8cd3ab610dd076261f1cfe0180dafff105e5ed5e84d0461e0e9025380c2

```lean
41: local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
42: 
43: /-- The native local equation gives the literal physical graph equation. -/
44: theorem raw_physical_graph_equation (hf : form.IsNondegenerate)
45:     (D : ContinuationData form) {w : R2 → M} {z : R2}
46:     (hw : MDifferentiableAt Ib I w z) (he : ContinuationEquationAt D w z) :
47:     IsComplexLinearMap (AlmostComplexStructure.product ℝ)
48:       ((continuationPhysicalGraphACS hf D).almostComplexStructureAt (z, w z))
49:       (mfderiv Ib Ig (fun q ↦ (q, w q)) z).toLinearMap := by
50:   have hg (v : R2) : mfderiv Ib Ig (fun q ↦ (q, w q)) z v =
51:       (v, mfderiv Ib I w z v) := by
```

```lean
114:     (D : SmoothFamily form) (a : ℝ) {w : R2 → M} {z : R2}
115:     (hw : MDifferentiableAt Ib I w z)
116:     (he : ContinuationEquationAt (D.data a) w z) :
117:     IsComplexLinearMap (AlmostComplexStructure.product ℝ)
118:       ((parameterGaugedStructure W κ hκ hf D a).almostComplexStructureAt
119:         (parameterStraightenedGraph W κ hκ a w z))
120:       (mfderiv Ib Ig (parameterStraightenedGraph W κ hκ a w) z).toLinearMap := by
121:   let G := parameterGauge (F := F) W κ hκ a
122:   let v := parameterStraightenedGraph W κ hκ a w
123:   let Jp := continuationPhysicalGraphACS hf (D.data a)
124:   let Jg := parameterGaugedStructure W κ hκ hf D a
125:   have hv : MDifferentiableAt Ib Ig v z :=
126:     (G.symm.contMDiff.mdifferentiableAt (by simp)).comp z
127:       (mdifferentiableAt_id.prodMk hw)
128:   have hchain := mfderiv_comp z (G.contMDiff.mdifferentiableAt (by simp)) hv
129:   have hrec : G ∘ v = fun q ↦ (q,w q) :=
130:     funext (parameterStraightenedGraph_recover W κ hκ a w)
131:   rw [hrec] at hchain
132:   have hrec0 : G (v z) = (z,w z) := parameterStraightenedGraph_recover W κ hκ a w z
133:   have hp := raw_physical_graph_equation hf (D.data a) hw he
134:   rw [isComplexLinearMap_stdComplexLine_iff] at hp ⊢
135:   simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
136:     stdComplexLineReal_eq, stdComplexLineImag_eq] at hp ⊢
137:   have hinj : Injective (mfderiv Ig Ig G (v z)) := by
138:     rw [← G.mfderivToContinuousLinearEquiv_coe (by simp)]
139:     exact (G.mfderivToContinuousLinearEquiv (by simp) (v z)).injective
140:   apply hinj
141:   change mfderiv Ig Ig G (v z) (mfderiv Ib Ig v z (0,1)) =
142:     mfderiv Ig Ig G (v z) (Jg (v z) (mfderiv Ib Ig v z (1,0)))
143:   have hpull := SmoothAlmostComplexStructure.mfderiv_pullback_apply G Jp
144:     (v z) (mfderiv Ib Ig v z (1,0))
145:   rw [show Jg = SmoothAlmostComplexStructure.pullback G Jp from rfl, hpull, hrec0]
146:   exact (DFunLike.congr_fun hchain (0,1)).symm.trans
147:     (hp.trans (congrArg (Jp (z,w z)) (DFunLike.congr_fun hchain (1,0))))
148: 
149: /-- The given physical lower trace is straightened to the same fixed label. -/
150: theorem parameterStraightenedGraph_lower (a : ℝ) (w : R2 → M)
```

```lean
```

## JainFirst/Unconditional/ContinuationHomotopySmallEnergy/TranslatedSmoothFamily.lean

SHA256 52c8a1706a6e4a0283f7bb1950af2a5c52218d1ae50055a9d1bc6e428aca2bda

```lean
42: 
43: variable {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
44:   (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (b c : Λ)
45: 
46: /-- The same affine original members, packaged before any real parameter
47: is chosen. -/
48: def affineSmoothFamily : SmoothFamily form where
49:   hamiltonian := ⟨fun q ↦ (affineMember F b c q.1.1).hamiltonian (q.1.2,q.2),
50:     affineMember_jointSmooth_hamiltonian F b c⟩
51:   complexStructure := (SmoothFamily.constant D₀).complexStructure
52:   tame := (SmoothFamily.constant D₀).tame
53:   invariant := (SmoothFamily.constant D₀).invariant
54: 
55: /-- Freezing the smooth package returns exactly the original member. -/
56: theorem affineSmoothFamily_data (a : ℝ) :
57:     (affineSmoothFamily F b c).data a = affineMember F b c a := by
58:   apply data_eq_of_agreesAt
59:   intro z
60:   constructor
61:   · intro x
```

```lean
109:     translatedData_fixedDirection_jointSmooth Kfirst Ksecond bfirst bsecond c⟩
110:   complexStructure := (SmoothFamily.constant (ContinuationData.ofStripData A)).complexStructure
111:   tame := (SmoothFamily.constant (ContinuationData.ofStripData A)).tame
112:   invariant := (SmoothFamily.constant (ContinuationData.ofStripData A)).invariant
113: 
114: /-- The whole frozen datum, including its original structure, is literal. -/
115: theorem translatedMovingSmoothFamily_data (T : ℝ) :
116:     (translatedMovingSmoothFamily Kfirst Ksecond bfirst bsecond c).data T =
117:       translatedData Kfirst Ksecond bfirst bsecond T c := by
118:   apply data_eq_of_agreesAt
119:   intro z
120:   constructor
121:   · intro x
122:     rfl
123:   · intro x
124:     change ((SmoothFamily.constant (ContinuationData.ofStripData A)).data T).complexStructure.tangentEndomorphism
125:       (z,x) = _
126:     exact ((SmoothFamily.constant_agrees (ContinuationData.ofStripData A) T z).2 x).trans
127:       (congrArg (fun J ↦ J.tangentEndomorphism (z,x))
128:         (translatedData_sameComplexStructure Kfirst Ksecond bfirst bsecond T c)).symm
129: 
130: end Moving
131: 
132: /-- Translate only the source coordinate of an already supplied smooth
133: family.  The family parameter is retained independently of the shift. -/
134: def sourceShiftSmoothFamily (F : SmoothFamily form) (k : ℝ) : SmoothFamily form := by
135:   let shift : ℝ × R2 → ℝ × R2 := fun q ↦ (q.1,(q.2.1+k,q.2.2))
136:   have hs : ContMDiff (𝓘(ℝ).prod S) 𝓘(ℝ) ∞
137:       (fun q : ℝ × R2 ↦ q.2.1) :=
138:     contDiff_fst.contMDiff.comp contMDiff_snd
```

## JainFirst/Unconditional/ContinuationHomotopySmallEnergy/UniformTame.lean

SHA256 f7ba3a152fa5161071f0d30f61ddbdb91fb052bedbc90d21fdd1907b724012da

```lean
56:     (J : ContMDiffAlmostComplexStructureFamily Ig (R2 × M) Ib R2 ⊤)
57:     (hH : ∀ p : R2 × (R2 × M), ∀ v : TangentSpace Ig p.2,
58:       (J.tangentEndomorphism p v).1 = (-v.1.2, v.1.1))
59:     {K : Set (R2 × (R2 × M))} (hK : IsCompact K)
60:     (hV : ∀ p ∈ K, ∀ v : TangentSpace I p.2.2, v ≠ 0 →
61:       0 < form.eval₂ p.2.2 v (J.tangentEndomorphism p (0, v)).2) :
62:     ∃ (C : ℝ) (hC : 0 < C), ∀ p ∈ K,
63:       ∀ v : TangentSpace Ig p.2, v ≠ 0 →
64:         0 < ((graphPlaneForm C hC.ne').prod form).eval₂ p.2 v
65:           (J.tangentEndomorphism p v) := by
66:   classical
67:   have hx (p : K) : ∃ (C : ℝ) (hC : 0 < C),
68:       (p : R2 × (R2 × M)) ∈
69:         graphTameLocus ((graphPlaneForm 1 one_ne_zero).prod
70:           ((graphPlaneForm C hC.ne').prod form)) (frozenFamilyStructure J) := by
71:     let A : (R2 × E) →L[ℝ] (R2 × E) := J.tangentEndomorphism p
72:     let B : E →L[ℝ] E →L[ℝ] ℝ :=
73:       (form.bilinFormAt p.val.2.2).toContinuousBilinearMap
74:     have hv : ∀ v : E, v ≠ 0 → 0 < B v (A (0, v)).2 := by
75:       intro v hv
```

## JainFirst/Unconditional/ContinuationHomotopySmallEnergy/TranslatedTracks.lean

SHA256 0a35c2f9f5d12340831fcfc2585c1ab62241987ed7aae2bf16641a22c8eec7f3

```lean
42: /-- The literal round-trip clock with a fixed source-patch offset, tapered
43: only in the transverse coordinate so the original upper trace is fixed. -/
44: def translatedClockExtended (forward : Bool) (k : ℝ) (p : ℝ × R2) : ℝ :=
45:   (1-p.2.2) * compactClock forward p.1 (stripParameter (p.2.1+k))
46: 
47: theorem translatedClockExtended_smooth (forward : Bool) (k : ℝ) :
48:     ContDiff ℝ ∞ (translatedClockExtended forward k) := by
49:   exact (contDiff_const.sub (contDiff_snd.comp contDiff_snd)).mul
50:     ((contDiff_compactClock_stripParameter forward).comp
51:       (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).add contDiff_const)))
52: 
53: theorem translatedClockExtended_lower (forward : Bool) (k T : ℝ)
54:     {z : R2} (hz : z.2 = 0) :
55:     translatedClockExtended forward k (T,z) =
56:       compactClock forward T (stripParameter (z.1+k)) := by
57:   simp [translatedClockExtended,hz]
58: 
59: theorem translatedClockExtended_upper (forward : Bool) (k T : ℝ)
60:     {z : R2} (hz : z.2 = 1) : translatedClockExtended forward k (T,z) = 0 := by
61:   simp [translatedClockExtended,hz]
62: 
63: /-- The original one-way clock, independent of the affine perturbation
64: parameter. That parameter changes the Hamiltonian, not the physical brane. -/
65: def affineClockExtended (forward : Bool) (p : ℝ × R2) : ℝ :=
66:   (1-p.2.2) * movingBoundaryClock forward (stripParameter p.2.1)
67: 
68: theorem affineClockExtended_smooth (forward : Bool) :
69:     ContDiff ℝ ∞ (affineClockExtended forward) := by
70:   exact (contDiff_const.sub (contDiff_snd.comp contDiff_snd)).mul
71:     ((contDiff_movingBoundaryClock_stripParameter forward).comp
72:       (contDiff_fst.comp contDiff_snd))
73: 
74: theorem affineClockExtended_lower (forward : Bool) (a : ℝ)
75:     {z : R2} (hz : z.2 = 0) :
76:     affineClockExtended forward (a,z) = movingBoundaryClock forward (stripParameter z.1) := by
77:   simp [affineClockExtended,hz]
78: 
79: theorem affineClockExtended_upper (forward : Bool) (a : ℝ)
80:     {z : R2} (hz : z.2 = 1) : affineClockExtended forward (a,z) = 0 := by
81:   simp [affineClockExtended,hz]
82: 
```

```lean
137: /-- In the translated left source coordinate the original map is shifted
138: by -T. The retained affine coefficient is relativeScale T, not its limit. -/
139: theorem translatedData_left_source_reading {T : ℝ} (hT : 1 ≤ T)
140:     (z : R2) (hz : z.1 ≤ 2*T) :
141:     AgreesAt (translatedData Kfirst Ksecond bfirst bsecond T c)
142:       (affineMember Kfirst bfirst c.1 (relativeScale T)) (z+(-T,0)) z := by
143:   have hs : z.1-T ≤ T := by linarith
144:   have h := translatedData_left_affineMember Kfirst Ksecond bfirst bsecond c hT hs z.2
145:   have hp : (z.1-T,z.2) = z+(-T,0) := by ext <;> simp [sub_eq_add_neg]
146:   have hz' : (z.1-T+T,z.2) = z := by ext <;> simp
147:   rw [hp,hz'] at h
148:   exact h
149: 
150: /-- In the right source coordinate the identical original map is shifted
151: by T and uses the original opposite-direction one-way coefficient. -/
152: theorem translatedData_right_source_reading {T : ℝ} (hT : 1 ≤ T)
153:     (z : R2) (hz : 1-2*T ≤ z.1) :
154:     AgreesAt (translatedData Kfirst Ksecond bfirst bsecond T c)
155:       (affineMember Ksecond bsecond c.2 (relativeScale T)) (z+(T,0)) z := by
156:   have hs : 1-T ≤ z.1+T := by linarith
157:   have h := translatedData_right_affineMember Kfirst Ksecond bfirst bsecond c hT hs z.2
158:   have hp : (z.1+T,z.2) = z+(T,0) := by ext <;> simp
159:   have hz' : (z.1+T-T,z.2) = z := by ext <;> simp
160:   rw [hp,hz'] at h
161:   exact h
162: 
163: end Coefficients
164: 
165: section Tracks
```

```lean
177: /-- The true short-neck lower trace is the image of one fixed outgoing
178: support under the actual jointly smooth clock, including either source patch. -/
179: theorem translatedTrack_gauge_image (T k : ℝ) {z : R2} (hz : z.2 = 0) :
180:     lowerTrack G edge hRef upper hUpper W axes forward T (stripParameter (z.1+k)) =
181:       planarGaugeMotion W (translatedClockExtended forward k (T,z)) ''
182:         cobordismFixedBoundaryLower W.outgoingProfile
183:           (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) := by
184:   rw [translatedClockExtended_lower forward k T hz]
185:   exact planarGaugeMotion_lower_image W _ _
186: 
187: /-- The same outgoing support straightens every affine member; the moving
188: track has no dependence on that member's perturbation parameter. -/
189: theorem affineTrack_gauge_image (a : ℝ) {z : R2} (hz : z.2 = 0) :
190:     movingLowerTrack G edge hRef upper hUpper W axes forward (stripParameter z.1) =
191:       planarGaugeMotion W (affineClockExtended forward (a,z)) ''
192:         cobordismFixedBoundaryLower W.outgoingProfile
193:           (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) := by
194:   rw [affineClockExtended_lower forward a hz]
195:   exact planarGaugeMotion_lower_image W _ _
196: 
197: /-- The negative collar has exactly the original starting lower brane. -/
198: theorem translatedTrack_negative_tail {T s : ℝ} (hT : 0 ≤ T) (hs : s ≤ -T) :
199:     lowerTrack G edge hRef upper hUpper W axes forward T (stripParameter s) =
200:       movingLowerTrack G edge hRef upper hUpper W axes forward chordStart := by
201:   unfold lowerTrack movingLowerTrack profile movingProfile
202:   rw [compactClock_stripParameter,clock_negative_tail hT hs,
203:     movingBoundaryClock_chordStart]
204:   cases forward <;> simp
205: 
206: /-- The positive collar returns to that same brane; the opposite one-way
207: orientation does not change the final round-trip boundary label. -/
208: theorem translatedTrack_positive_tail {T s : ℝ} (hT : 0 ≤ T) (hs : T+1 ≤ s) :
209:     lowerTrack G edge hRef upper hUpper W axes forward T (stripParameter s) =
210:       movingLowerTrack G edge hRef upper hUpper W axes forward chordStart := by
211:   unfold lowerTrack movingLowerTrack profile movingProfile
212:   rw [compactClock_stripParameter,clock_positive_tail hT hs,
213:     movingBoundaryClock_chordStart]
214:   cases forward <;> simp
215: 
216: /-- One unchanged original label covers both common short-neck collars. -/
```

## JainFirst/Unconditional/ContinuationHomotopySmallEnergy/TranslatedReading.lean

SHA256 60993488da2f2922f8584a191c883d4b82bf38eb4778cc5e6810d8086b6a8b68

```lean
75:     mfderiv S I (stripMap m) w
76:   have hd : d (compactStripShift a u.map) z = d u.map (z+(a,0)) :=
77:     u.compactStripShift_mfderiv a z hz
78:   have hdt := shifted_continuation_timeDerivative_of_agrees u a hz h
79:   have hzs : z+(a,0) ∈ openStrip := by
80:     change z.2+0 ∈ Ioo (0 : ℝ) 1
81:     rwa [add_zero]
82:   let J (w : R2) (x : M) : E →L[ℝ] E :=
83:     D'.complexStructure.tangentEndomorphism (w,x)
84:   let J₀ (w : R2) (x : M) : E →L[ℝ] E :=
85:     D.complexStructure.tangentEndomorphism (w,x)
86:   have hJ : J₀ (z+(a,0)) (stripMap u.map (z+(a,0))) =
```

## JainFirst/Unconditional/ContinuationHomotopySmallEnergy/TranslatedParameters.lean

SHA256 7c34611c3f50b94f2b2909c4783fbded1148c8acc533fc40884a334aaa556352

```lean
35: 
36: /-- The fixed affine segment of original Hilbert parameters. -/
37: def affineParameter (b c : Λ) (a : ℝ) : Λ := b + a • c
38: 
39: theorem contDiff_affineParameter (b c : Λ) :
40:     ContDiff ℝ ∞ (affineParameter b c) :=
41:   contDiff_const.add (contDiff_id.smul contDiff_const)
42: 
43: theorem isCompact_affineParameter_segment (b c : Λ) :
44:     IsCompact (affineParameter b c '' Icc (0 : ℝ) 1) :=
45:   isCompact_Icc.image (contDiff_affineParameter b c).continuous
46: 
47: theorem relativeScale_mem_parameterInterval {T : ℝ} (hT : 0 ≤ T) :
48:     relativeScale T ∈ Icc (0 : ℝ) 1 :=
49:   ⟨relativeScale_nonneg T, relativeScale_le_one hT⟩
50: 
51: /-- The actual relative parameter lies in one compact segment fixed before
52: all neck lengths, without a new choice of continuation member. -/
53: theorem shiftedParameter_mem_compact_segment (b c : Λ) {T : ℝ} (hT : 0 ≤ T) :
54:     shiftedParameter b T c ∈ affineParameter b c '' Icc (0 : ℝ) 1 :=
55:   ⟨relativeScale T, relativeScale_mem_parameterInterval hT, rfl⟩
56: 
```

```lean
65: /-- A real-parameter family of the original members on a fixed affine line.
66: No boundary condition or complex structure is replaced. -/
67: def affineMember
68:     (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
69:     (b c : Λ) (a : ℝ) : ContinuationData form :=
70:   F.data (affineParameter b c a)
71: 
72: theorem affineMember_sameComplexStructure
73:     (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
74:     (b c : Λ) (a : ℝ) :
75:     (affineMember F b c a).complexStructure = D₀.complexStructure :=
76:   F.sameComplexStructure _
77: 
78: /-- Joint smoothness in the compact real parameter, the original source
```

```lean
107: /-- Exact left-window data at every finite long neck.  The compact-family
108: parameter is the actual relative multiplier; it has not been set to zero. -/
109: theorem translatedData_left_affineMember {T s : ℝ} (hT : 1 ≤ T) (hs : s ≤ T)
110:     (t : ℝ) :
111:     AgreesAt (translatedData Kfirst Ksecond bfirst bsecond T c)
112:       (affineMember Kfirst bfirst c.1 (relativeScale T)) (s,t) (s+T,t) := by
113:   constructor
114:   · intro x
115:     exact data_hamiltonian_left Kfirst Ksecond
116:       (shiftedParameter bfirst T c.1) (shiftedParameter bsecond T c.2) hT hs t x
117:   · intro x
118:     exact data_structure_member Kfirst Ksecond Kfirst
119:       (shiftedParameter bfirst T c.1) (shiftedParameter bsecond T c.2)
120:       (affineParameter bfirst c.1 (relativeScale T)) T s (s+T) t x
121: 
122: /-- Exact right-window data at every finite long neck, retaining the
123: same independently supplied second member and relative direction. -/
124: theorem translatedData_right_affineMember {T s : ℝ} (hT : 1 ≤ T) (hs : 1-T ≤ s)
125:     (t : ℝ) :
126:     AgreesAt (translatedData Kfirst Ksecond bfirst bsecond T c)
127:       (affineMember Ksecond bsecond c.2 (relativeScale T)) (s,t) (s-T,t) := by
128:   constructor
129:   · intro x
130:     exact data_hamiltonian_right Kfirst Ksecond
131:       (shiftedParameter bfirst T c.1) (shiftedParameter bsecond T c.2) hT hs t x
132:   · intro x
133:     exact data_structure_member Kfirst Ksecond Ksecond
134:       (shiftedParameter bfirst T c.1) (shiftedParameter bsecond T c.2)
135:       (affineParameter bsecond c.2 (relativeScale T)) T s (s-T) t x
136: 
```

## JainFirst/Unconditional/ContinuationHomotopySmallEnergy/SelectedGradient.lean

SHA256 b8bc64db5c0b64d60cf99e36e5b51d4435a8190d11625f74bdadd9ae78db5798

```lean
83:   let P := originalHeightData hRef upper hUpper a (∅,false)
84:   let L := lowerBrane G φ edge P (contDiff_cylindricalTestProfile Wb.H (Wb.C+1))
85:   let Up := upperBrane edge hR s
86:   let Qlower := compactSupport edge (originalMovedLower G hRef upper hUpper a)
87:   let _ : L.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
88:   let _ : Up.model.Boundaryless := inferInstanceAs
89:     ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
90:   let _ : IsManifold L.model ∞ L.carrier := lowerBrane_isManifold G φ edge P _
91:   let _ : IsManifold Up.model ∞ Up.carrier := upperBrane_isManifold edge hR s
92:   have hLo : hf.IsLagrangianEmbedding L.model L.embedding := lowerBrane_isLagrangian G φ edge P _
93:   have hUp : hf.IsLagrangianEmbedding Up.model Up.embedding := upperBrane_isLagrangian edge hR s
94:   have hclLo : IsClosed (range L.embedding) :=
95:     (lowerBrane_isProperMap G φ edge P (contDiff_cylindricalTestProfile Wb.H (Wb.C+1))).isClosedMap.isClosed_range
96:   have hclUp : IsClosed (range Up.embedding) := (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
97:   have hRange : range L.embedding = cobordismFixedBoundaryLower Wb.outgoingProfile Qlower := by
98:     rw [show range L.embedding = L.support from rfl, lowerBrane_support]
99:     erw [← originalMovedLower_eq_finalLower G hRef upper hUpper a (∅,false)]
100:     rfl
101:   let K := cylindricalCompactPerturbationRegion edge Wb
102:   have hK : IsCompact K := isCompact_cylindricalCompactPerturbationRegion edge Wb
103:   obtain ⟨δ,hδ,C,hC,h⟩ := exists_original_translated_gradient Wb Qlower forward hf
104:     Kfirst.family Ksecond.family bfirst bsecond c hLo hUp hclLo hclUp hRange hK
```

## JainFirst/Unconditional/ContinuationJets/C0SmoothOpen.lean

SHA256 185bf6c1be63bc79a3a5d4fd4d1cfb95643d7711244486e26260bb3064a3c55b

```lean
70: /-- On one fixed window, eventually exact original graph equations and
71: traces, value convergence and compact-local first-gradient bounds imply all
72: closed-strip chart jets of the original physical readout, on the full sequence. -/
73: theorem open_graph_window_smooth_readback_eventually
74:     {Ω : SmoothTwoForm I M} (hΩ : Ω.IsNondegenerate)
75:     (J : SmoothAlmostComplexStructure I M) (U : Opens M) (base : U)
76:     (hTame : SmoothTwoForm.Tames (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω : SmoothTwoForm I U)
77:       (restrictGraphStructure J U))
78:     {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hΩ.IsLagrangianEmbedding I₀ j₀)
79:     (hj₁ : hΩ.IsLagrangianEmbedding I₁ j₁) (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
80:     {e : M → Y} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, Y) ∞ e)
81:     {P : M → N} (hP : ContMDiff I I' ∞ P)
82:     {u : ℕ → R2 → M} {v : R2 → M} {V : Set R2} (hV : IsOpen V)
83:     (hu : ∀ n, ContMDiffOn IR I ∞ (u n) (closedStrip ∩ V))
84:     (hv : ContinuousOn v (closedStrip ∩ V))
85:     (hU : ∀ n, MapsTo (u n) (closedStrip ∩ V) U)
86:     (hvU : MapsTo v (closedStrip ∩ V) U)
87:     (hval : TendstoLocallyUniformlyOn u v atTop (closedStrip ∩ V))
88:     (hEquations : ∀ᶠ n in atTop,
89:       (∀ z ∈ openStrip ∩ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
90:         (J.almostComplexStructureAt (u n z)) (mfderiv IR I (u n) z).toLinearMap) ∧
91:       (∀ z ∈ (closedStrip ∩ V), z.2 = 0 → u n z ∈ range j₀) ∧
92:       (∀ z ∈ (closedStrip ∩ V), z.2 = 1 → u n z ∈ range j₁))
93:     (hgrad : ∀ Q, IsCompact Q → Q ⊆ complexStrip ∩ L ⁻¹' V → ∃ C, ∀ n, ∀ z ∈ Q,
94:       ‖fderivWithin ℝ (e ∘ u n ∘ L) complexStrip z‖ ≤ C) :
95:     ContMDiffOn IC I' ∞ (P ∘ v ∘ L) (complexStrip ∩ L ⁻¹' V) ∧
96:     ∀ (p : N) (k : ℕ), TendstoLocallyUniformlyOn
97:       (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ u n ∘ L) complexStrip)
98:       (iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ v ∘ L) complexStrip) atTop
99:       ((complexStrip ∩ L ⁻¹' V) ∩ (P ∘ v ∘ L) ⁻¹' (extChartAt I' p).source) := by
100:   let Vc := L ⁻¹' V
101:   have hVc : IsOpen Vc := hV.preimage Complex.equivRealProdCLM.continuous
102:   let S := complexStrip ∩ Vc
103:   have hMap : MapsTo L S (closedStrip ∩ V) := fun _ hz ↦ ⟨hz.1,hz.2⟩
104:   let w (n : ℕ) := openGraphLift U base (u n) ∘ L
```

## JainFirst/Unconditional/ContinuationJets/C0GradientNormalized.lean

SHA256 abf1c2a4b1e1de1af5c810e4727b8b3024b76679ff8971b18b4aa5d175fb0f56

```lean
44: /-- The actual normalized whole-plane graph cannot occur in a locally
45: uniformly convergent sequence. Only its original local source window is used. -/
46: theorem not_normalized_plane_of_locallyUniformly
47:     {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
48:     (J : SmoothAlmostComplexStructure I M)
49:     {w : ℕ → ℂ → M} {v₀ : ℂ → M} {z₀ : ℂ}
50:     (hz₀ : z₀ ∈ complexStrip)
51:     (hw : ∀ n, ContMDiffOn IC I ∞ (w n) (complexStrip ∩ ball z₀ 1))
52:     (hCR : ∀ n z, z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
53:       mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
54:     {K : Set M} (hK : IsCompact K)
55:     (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
56:     (hv₀ : ContinuousOn v₀ (complexStrip ∩ ball z₀ 1))
57:     (hval : TendstoLocallyUniformlyOn w v₀ atTop (complexStrip ∩ ball z₀ 1))
58:     {c : ℕ → ℂ} {ε R : ℕ → ℝ}
59:     (hc : Tendsto c atTop (𝓝 z₀))
60:     (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
61:     (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
62:     (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
63:     (hR : Tendsto R atTop atTop)
64:     (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
65:     (hScale : ∀ᶠ n in atTop,
66:       ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
67:       ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
68:         ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) : False := by
69:   obtain ⟨σ, v, hσ, -, -, hNorm, -, hValues, -, -⟩ :=
70:     exists_smooth_plane_graph_limit_of_normalized he he' J hw hCR hK hConf
71:       hc hb ht hε hε₀ hR hShrink hScale
72:   have hz : z₀ ∈ complexStrip ∩ ball z₀ 1 := ⟨hz₀, mem_ball_self one_pos⟩
73:   have hg (z : ℂ) (_hz : z ∈ (univ : Set ℂ)) :
74:       Tendsto (fun n ↦ StableExtraction.planeRescale (c (σ n)) (ε (σ n)) z)
```

```lean
98: /-- The same exclusion includes both boundary edges and a zero limiting
99: rescaled distance to the edge. The normalized derivative is taken within the
100: closed half-plane, so no extension through a boundary is assumed. -/
101: theorem not_normalized_halfPlane_of_locallyUniformly
102:     {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
103:     {form : SmoothTwoForm I M} {hω : form.IsNondegenerate}
104:     {j : N → M} (hL : hω.IsLagrangianEmbedding I' j) (hC : IsClosed (range j))
105:     (J : SmoothAlmostComplexStructure I M) (hTame : form.Tames J)
106:     (upper : Bool) {w : ℕ → ℂ → M} {v₀ : ℂ → M} {z₀ : ℂ}
107:     (hw : ∀ n, ContMDiffOn IC I ∞ (w n) (complexStrip ∩ ball z₀ 1))
108:     (hCR : ∀ n z, z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
109:       mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
110:     (hTrace : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 →
111:       z.im = (if upper then 1 else 0) → w n z ∈ range j)
112:     {K : Set M} (hK : IsCompact K)
113:     (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
114:     (hv₀ : ContinuousOn v₀ (complexStrip ∩ ball z₀ 1))
115:     (hval : TendstoLocallyUniformlyOn w v₀ atTop (complexStrip ∩ ball z₀ 1))
116:     {c : ℕ → ℂ} {ε R : ℕ → ℝ}
117:     (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 z₀))
118:     (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
119:     (hR : Tendsto R atTop atTop)
120:     (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
121:     {b : ℝ} (hb : 0 ≤ b)
122:     (hGap : Tendsto (fun n ↦ (if upper then 1 - (c n).im else (c n).im) / ε n)
123:       atTop (𝓝 b))
124:     (hScale : ∀ᶠ n in atTop,
125:       ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
126:       ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
127:         ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) : False := by
128:   have hz₀ : z₀.im = if upper then 1 else 0 := by
129:     cases upper
130:     · exact im_eq_zero_of_finite_lower_distance hc hε hε₀ hGap
131:     · exact im_eq_one_of_finite_upper_distance hc hε hε₀ hGap
132:   have hzS : z₀ ∈ complexStrip :=
133:     isClosed_complexStrip.mem_of_tendsto hc (Eventually.of_forall hcS)
```

## JainFirst/Unconditional/ContinuationJets/C0GradientOpen.lean

SHA256 a97d94b07bd8b69b15e1819eb3f40d6a72042c56900babc9295486bbdeb71ba5

```lean
93: /-- The locally tame open graph, with its actual original embedding and
94: labels, excludes every normalized derivative blow-up of a value-convergent
95: sequence. The local lift is used only inside the original unit window. -/
96: theorem not_normalized_open_graph_of_locallyUniformly
97:     {Ω : SmoothTwoForm I M} (hΩ : Ω.IsNondegenerate)
98:     (J : SmoothAlmostComplexStructure I M) (U : Opens M) (base : U)
99:     (hTame : SmoothTwoForm.Tames
100:       (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω : SmoothTwoForm I U)
101:       (restrictGraphStructure J U))
102:     {j₀ : N₀ → M} {j₁ : N₁ → M}
103:     (hj₀ : hΩ.IsLagrangianEmbedding I₀ j₀) (hj₁ : hΩ.IsLagrangianEmbedding I₁ j₁)
104:     (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
105:     {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
106:     {w : ℕ → ℂ → M} {v₀ : ℂ → M} {z₀ : ℂ}
107:     (hw : ∀ n, ContMDiffOn IC I ∞ (w n) (complexStrip ∩ ball z₀ 1))
108:     (hCR : ∀ n z, z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
109:       mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
110:     (hTrace₀ : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 → z.im = 0 → w n z ∈ range j₀)
111:     (hTrace₁ : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 → z.im = 1 → w n z ∈ range j₁)
112:     {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
113:     (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
114:     (hvU : MapsTo v₀ (complexStrip ∩ ball z₀ 1) U)
115:     (hv₀ : ContinuousOn v₀ (complexStrip ∩ ball z₀ 1))
116:     (hval : TendstoLocallyUniformlyOn w v₀ atTop (complexStrip ∩ ball z₀ 1))
117:     {c : ℕ → ℂ} {ε R : ℕ → ℝ}
118:     (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 z₀))
119:     (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
120:     (hR : Tendsto R atTop atTop)
121:     (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
122:     (hScale : ∀ᶠ n in atTop,
123:       ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
124:       ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
125:         ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) : False := by
```

## JainFirst/Unconditional/ContinuationJets/C0Smooth.lean

SHA256 fb4e62883051dadc264244ce1e827bab5b04882e638c978648079cfcee46ae10

```lean
76: spatial derivative on every compact closed-strip chart window. The same
77: full sequence is used. No gradient or higher-jet convergence is a premise. -/
78: theorem graph_readout_jets_of_locallyUniformly
79:     {form : SmoothTwoForm I M} (hf : form.IsNondegenerate)
80:     (J : SmoothAlmostComplexStructure IG (R2 × M))
81:     (hH : ∀ p (a : TangentSpace IG p), (J p a).1 = (-a.1.2, a.1.1))
82:     (hT : ∀ (p : R2 × M) (a : TangentSpace I p.2), a ≠ 0 →
83:       0 < form.eval₂ p.2 a (J p (0, a)).2)
84:     {j₀ : N₀ → M} {j₁ : N₁ → M}
85:     (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
86:     (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
87:     {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion IG 𝓘(ℝ, W) ∞ e)
88:     {P : R2 × M → N} (hP : ContMDiff IG I' ∞ P)
89:     {w : ℕ → R2 → R2 × M} {v₀ : R2 → R2 × M}
90:     (hw : ∀ n, ContMDiffOn IR IG ∞ (w n) closedStrip)
91:     (hv₀ : ContinuousOn v₀ closedStrip)
92:     (hval : TendstoLocallyUniformlyOn w v₀ atTop closedStrip)
93:     (hLocalEquation : ∀ A : Set R2, IsCompact A → ∀ᶠ n in atTop,
94:       (∀ z ∈ openStrip ∩ A, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
95:         (J.almostComplexStructureAt (w n z)) (mfderiv IR IG (w n) z).toLinearMap) ∧
96:       (∀ z ∈ closedStrip ∩ A, z.2 = 0 →
97:         w n z ∈ {q : R2 | q.2 = 0} ×ˢ range j₀) ∧
98:       (∀ z ∈ closedStrip ∩ A, z.2 = 1 →
99:         w n z ∈ {q : R2 | q.2 = 1} ×ˢ range j₁)) :
100:     ∀ p (A : Set R2), IsCompact A →
101:       A ⊆ closedStrip ∩ (P ∘ v₀) ⁻¹' (extChartAt I' p).source → ∀ k,
102:       TendstoUniformlyOn
103:         (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ w n) closedStrip)
104:         (iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ v₀) closedStrip) atTop A := by
105:   have hLocalCompact (A : Set R2) (hA : IsCompact A) :
106:       ∃ K : Set (R2 × M), IsCompact K ∧
107:         ∀ n, MapsTo (w n) (closedStrip ∩ A) K := by
108:     obtain ⟨K, hK, hwK, _⟩ := exists_compact_target_of_locallyUniformlyOn
109:       (hA.inter_left (isClosed_Icc.preimage continuous_snd : IsClosed closedStrip))
110:       (inter_subset_left : closedStrip ∩ A ⊆ closedStrip)
111:       (fun n ↦ (hw n).continuousOn) hv₀ hval
112:     exact ⟨K, hK, hwK⟩
113:   have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
114:   have hwc (n : ℕ) : ContMDiffOn IC IG ∞ (w n ∘ L) complexStrip :=
115:     (hw n).comp hL.contMDiffOn (fun _ hz ↦ hz)
116:   have hvc : ContinuousOn (v₀ ∘ L) complexStrip :=
117:     hv₀.comp Complex.equivRealProdCLM.continuous.continuousOn (fun _ hz ↦ hz)
```

## JainFirst/Unconditional/ContinuationJets/CompactValues.lean

SHA256 80c543e85cb8c9f47ff442da9416b73b209351c844112415cc902141bb814391

```lean
52: This applies equally to windows meeting the boundary of a closed strip. -/
53: theorem exists_compact_target_of_locallyUniformlyOn
54:     {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
55:     {S A : Set X} (hA : IsCompact A) (hAS : A ⊆ S)
56:     {w : ℕ → X → Y} {v : X → Y}
57:     (hw : ∀ n, ContinuousOn (w n) S) (hv : ContinuousOn v S)
58:     (hlim : TendstoLocallyUniformlyOn w v atTop S) :
59:     ∃ K : Set Y, IsCompact K ∧ (∀ n, MapsTo (w n) A K) ∧ MapsTo v A K := by
60:   exact exists_compact_target_of_uniform_convergence_on_compact hA
61:     (fun n => (hw n).mono hAS) (hv.mono hAS)
62:     ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).1 (hlim.mono hAS))
63: 
64: end JainFirst.Unconditional.ContinuationJets
```

## JainFirst/Unconditional/ContinuationJets/Displacement.lean

SHA256 b854b2e85798ebe3d66572bd0162f0874e463bf107f5a6fe79b82aaa8632b0ca

```lean
43: /-- A fixed compact feature set gives one modulus for the original readout.
44: The feature and the readout remain the same for every neck length. -/
45: theorem exists_readout_displacement
46:     (A : FixedCoefficients incl F) {ε : ℝ} (hε : 0 < ε) :
47:     ∃ η > (0 : ℝ), ∀ f ∈ A.featureSet, ∀ v : X, ‖v‖ < η →
48:       dist (A.readout (f, v)) (A.readout (f, 0)) < ε := by
49:   have hK : IsCompact (A.featureSet ×ˢ closedBall (0 : X) 1) :=
50:     A.featureSet_compact.prod (isCompact_closedBall _ _)
51:   obtain ⟨η, hη, hUniform⟩ := Metric.uniformContinuousOn_iff.1
52:     (hK.uniformContinuousOn_of_continuous A.readout_smooth.continuous.continuousOn) ε hε
53:   refine ⟨min 1 η, lt_min zero_lt_one hη, ?_⟩
54:   intro f hf v hv
55:   have hv₁ : v ∈ closedBall (0 : X) 1 :=
```

```lean
68: physical displacement from the literal centre. The modulus is independent
69: of the centre, neck length, and boundary trace planes. -/
70: theorem exists_uniform_physical_displacement
71:     (A : FixedCoefficients incl F) (hδ : 0 ≤ δ) (hi : Isometry incl)
72:     {ε : ℝ} (hε : 0 < ε) :
73:     ∃ η > (0 : ℝ), ∀ {centre : C(Square, M)}
74:       (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
75:       (b : StripW1p δ S.planes 4), b ∈ S.tube.region → ‖b‖ < η →
76:       ∀ z ∈ Floer.closedStrip,
77:         dist (stripMap (S.tube.map b) z) (stripMap centre z) < ε := by
78:   obtain ⟨η, hη, hRead⟩ := exists_readout_displacement A hε
79:   obtain ⟨c, hc, hValue⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
80:     (I := I) (M := M) δ hδ
81:   refine ⟨η / c, div_pos hη hc, ?_⟩
82:   intro centre S b hb hSmall z hz
83:   have hv : ‖S.tube.value b ⟨z, hz⟩‖ < η := by
84:     have hFull : S.tube.fullBoundedValue b z = S.tube.value b ⟨z, hz⟩ := by
85:       rw [S.tube.fullBoundedValue_apply]
86:       congr 1
```

## JainFirst/Unconditional/ContinuationJets/ComponentValues.lean

SHA256 bec125fcd00207ef46834f6a4fd582b72bab14cd123ef7ca12e75a4dca88a3b0

```lean
72:     {input : C(ChordInterval, M)}
73:     {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
74:     (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
75:     (hδ : 0 ≤ δ) (hi : Isometry incl)
76:     (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
77:     (hNeck : ∀ n, T.start ≤ length n)
78:     (state : ∀ n, StripW1p δ (T.frames (length n) (hNeck n)).planes 4)
79:     (regional : ∀ n, state n ∈ (T.frames (length n) (hNeck n)).tube.region)
80:     (hSmall : Tendsto (fun n ↦ ‖state n‖) atTop (𝓝 0)) :
81:     TendstoLocallyUniformlyOn
82:       (fun n ↦ stripMap ((T.frames (length n) (hNeck n)).tube.map (state n)))
83:       (stripMap w.map) atTop Floer.closedStrip ∧
84:     TendstoLocallyUniformlyOn
85:       (fun n z ↦ stripMap ((T.frames (length n) (hNeck n)).tube.map (state n))
86:         (z - (length n, 0)))
87:       (stripMap u.map) atTop Floer.closedStrip := by
88:   have hWindow : ∀ Q : Set Point, IsCompact Q → Q ⊆ Floer.closedStrip →
89:       ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ Q,
90:         dist (stripMap w.map z)
91:           (stripMap ((T.frames (length n) (hNeck n)).tube.map (state n)) z) < ε ∧
92:         dist (stripMap u.map z)
93:           (stripMap ((T.frames (length n) (hNeck n)).tube.map (state n))
94:             (z - (length n, 0))) < ε := by
95:     intro Q hQ hStrip ε hε
```

```lean
145:       (fun n ↦ stripMap ((T.frames (length n) (hNeck n)).tube.map (state n)))
146:       (stripMap w.map) atTop Floer.closedStrip ∧
147:     TendstoLocallyUniformlyOn
148:       (fun n z ↦ stripMap ((T.frames (length n) (hNeck n)).tube.map (state n))
149:         (z + (length n, 0)))
150:       (stripMap u.map) atTop Floer.closedStrip := by
151:   have hWindow : ∀ Q : Set Point, IsCompact Q → Q ⊆ Floer.closedStrip →
152:       ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ Q,
153:         dist (stripMap w.map z)
154:           (stripMap ((T.frames (length n) (hNeck n)).tube.map (state n)) z) < ε ∧
155:         dist (stripMap u.map z)
156:           (stripMap ((T.frames (length n) (hNeck n)).tube.map (state n))
157:             (z + (length n, 0))) < ε := by
158:     intro Q hQ hStrip ε hε
159:     obtain ⟨a, ha⟩ := hQ.bddAbove_image
160:       (show ContinuousOn (fun z : Point ↦ |z.1|) Q from continuous_fst.abs.continuousOn)
161:     have hDisplacement := eventually_physical_displacement T.toBreakingFrameFamily hδ hi
162:       length hNeck state regional hSmall hε
163:     filter_upwards [hDisplacement,
164:       hLength.eventually (eventually_ge_atTop (2 * (a + 1)))] with n hn hLen z hzQ
165:     have hz := hStrip hzQ
166:     have hza := ha (mem_image_of_mem _ hzQ)
167:     have hP := T.preglue_at.at_length (length n) (hNeck n)
168:     have hCentral : z.1 ≤ length n / 2 - 1 := by
169:       linarith [(abs_le.1 hza).2]
170:     have hzEnd : z + (length n, 0) ∈ Floer.closedStrip := by
```

## JainFirst/Pairwise/NativeRelativeContinuationSectionMovingTube.lean

SHA256 548e90c733385a33ec3cb07ead01a0fc86f90e6e759fdd26cf13d91a305834e1

```lean
111: /-- The completed tube uses exactly the previously constructed physical map;
112: this is an equality on the entire compactified strip. -/
113: theorem relativeMovingTube_map (T₀ T : ℝ) (b : StripW1p δ planes 4) :
114:     (relativeMovingTube W forward S T₀ T).map b =
115:       sectionGaugePhysicalMap W forward T₀ T (S.map b) :=
116:   ContinuousMap.ext fun _ ↦ rfl
117: 
118: @[simp] theorem relativeMovingTube_map_reference (T : ℝ) (b : StripW1p δ planes 4) :
119:     (relativeMovingTube W forward S T T).map b = S.map b := by
120:   rw [relativeMovingTube_map, sectionGaugePhysicalMap_reference]
```

```lean
151: /-- A single neighborhood of a finite reference neck has common exact tails
152: for every completed state and the entire closed time interval. -/
153: theorem relativeMovingTube_local_tails (T₀ : ℝ) {T s : ℝ}
154:     (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
155:     (hs : s ∈ sourceTails (|T₀| + 2))
156:     (b : StripW1p δ planes 4) (t : ChordInterval) :
157:     (relativeMovingTube W forward S T₀ T).map b (stripParameter s, t) =
158:       S.map b (stripParameter s, t) := by
159:   rw [relativeMovingTube_map]
160:   exact sectionGaugePhysicalMap_local_tails W forward T₀ hT hs t (S.map b)
161: 
162: /-- On the identical dense smooth core the transported physical maps are
163: jointly smooth in the neck and both original strip coordinates. -/
```

## JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean

SHA256 4d5a1c0101b8fa5848c64ca3eb8174686c685a45600561273f96b72e18027f51

```lean
55: 
56: /-- The selected parameter is never reselected: the relative variation is
57: an explicitly vanishing affine translate in its original Hilbert space. -/
58: def shiftedParameter (b : Λ) (T : ℝ) (c : Λ) : Λ :=
59:   b + relativeScale T • c
60: 
61: @[simp] theorem shiftedParameter_zero (b : Λ) (T : ℝ) :
62:     shiftedParameter b T 0 = b := by simp [shiftedParameter]
63: 
64: @[simp] theorem shiftedParameter_zero_neck (b c : Λ) :
65:     shiftedParameter b 0 c = b := by simp [shiftedParameter]
66: 
67: theorem shiftedParameter_tendsto (b c : Λ) :
68:     Tendsto (fun T : ℝ ↦ shiftedParameter b T c) atTop (𝓝 b) := by
69:   simpa only [shiftedParameter, add_zero] using
70:     (tendsto_const_nhds (x := b)).add (tendsto_relativeScale_smul_zero c)
```

```lean
106:   exact data_zero Kplus Kminus _ _
107: 
108: theorem translatedData_sameComplexStructure (T : ℝ) (c : Λ × Λ) :
109:     (translatedData Kplus Kminus bplus bminus T c).complexStructure =
110:       (ContinuationData.ofStripData A).complexStructure := rfl
111: 
112: theorem translatedData_exact_tails {T : ℝ} (hT : 0 ≤ T) (c : Λ × Λ) :
113:     (translatedData Kplus Kminus bplus bminus T c).ExactOnStripData A
114:       (Iic (-T) ∪ Ici (T + 1)) :=
115:   data_exact_tails Kplus Kminus _ _ hT
116: 
117: theorem translatedData_exact_middle (T : ℝ) (c : Λ × Λ) :
118:     (translatedData Kplus Kminus bplus bminus T c).ExactOnStripData A
119:       (Icc (1 - T) T) :=
120:   data_exact_middle Kplus Kminus _ _ T
121: 
122: /-- Exact affine relative perturbation of the same selected baseline. -/
```

## JainFirst/Unconditional/HomotopyEndBreakingPreglue/Generic.lean

SHA256 3b6f2cd423bb551f543dcefa8145dcb538c8ae8c79f7838fe08af3d11dc3e488

```lean
49: 
50: /-- The actual negative autonomous tail, including its compactified endpoint. -/
51: structure NegativeExactTail (K : ContinuationData form)
52:     (lower upper : ChordInterval → Set M) (P : StripData form)
53:     (L₀ L₁ : Set M) (T : ℝ) : Prop where
54:   coefficients : K.ExactOnStripData P (Iic (-T))
55:   lower_eq : ∀ c, (c = chordStart ∨ ∃ s : ℝ, s ≤ -T ∧ c = stripParameter s) →
56:     lower c = L₀
57:   upper_eq : ∀ c, (c = chordStart ∨ ∃ s : ℝ, s ≤ -T ∧ c = stripParameter s) →
58:     upper c = L₁
59: 
60: /-- The actual positive autonomous tail, including its compactified endpoint. -/
61: structure PositiveExactTail (K : ContinuationData form)
62:     (lower upper : ChordInterval → Set M) (P : StripData form)
63:     (L₀ L₁ : Set M) (T : ℝ) : Prop where
64:   coefficients : K.ExactOnStripData P (Ici (T + 1))
65:   lower_eq : ∀ c, (c = chordFinish ∨ ∃ s : ℝ, T + 1 ≤ s ∧ c = stripParameter s) →
66:     lower c = L₀
67:   upper_eq : ∀ c, (c = chordFinish ∨ ∃ s : ℝ, T + 1 ≤ s ∧ c = stripParameter s) →
68:     upper c = L₁
69: 
```

```lean
76: /-- The original negative certificate at a neck whose splice lies in the
77: actual negative tail. The centre, formula and component maps are unchanged. -/
78: theorem negativeBreakingPreglueAtLength_of_tail (T : ℝ) (hT : 0 ≤ T)
79:     (hcol : NegativeExactTail K lower upper P L₀ L₁ T)
80:     {R : ℝ} (hcut : 2 * T + 4 ≤ R)
81:     (hS : ContMDiffOn 𝓘(ℝ, Point) I ∞ (C.negativeFormula w.map u.map R) (univ ×ˢ Width))
82:     (hN : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Width,
83:       C.straight u.map (z + (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
84:       C.straight w.map (z - (R / 2, 0)) ∈ C.chart.toOpenPartialHomeomorph.source ∧
85:       TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart.toOpenPartialHomeomorph ∘ C.straight u.map)
86:         (C.chart.toOpenPartialHomeomorph ∘ C.straight w.map) (R / 2) z ∈
87:           C.chart.toOpenPartialHomeomorph.target) :
88:     NegativeBreakingPreglueAtLength C w u R := by
89:   have h4 : 4 ≤ R := by linarith
90:   set f := C.negativeFormula w.map u.map R with hf_def
91:   have hfl : ∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 2) - 1 →
92:       f z = stripMap (compactStripShift R u.map) z := fun z _ hz ↦ by
93:     rw [hf_def, C.negativeFormula_left w.map u.map hz, stripMap_compactStripShift]
```

## JainFirst/Unconditional/ContinuationEquationContinuity/FramesNaturality.lean

SHA256 3e752e116b35f2b765bb94010bcbe38e654ed2ecebe35a4b28a887aa73a70750

```lean
93: physical-displacement law retained.  The radius, readout, actual target and
94: both boundary retractions are still chosen once before every centre/frame. -/
95: theorem exists_uniformCompactNativeTube_natural
96:     (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
97:     (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
98:     {KF : Set (CobordismFixedBoundaryFeatures E W)} (hKF : IsCompact KF)
99:     (hKFact : ∀ f ∈ KF, ActualFrameFeature i f)
100:     {Λ : ℝ} (hΛ : ∀ f ∈ KF, ‖f.2.2‖ ≤ Λ)
101:     {K₀ K₁ : Set W} (hK₀ : IsCompact K₀) (hK₀i : K₀ ⊆ range (i ∘ j₀))
102:     (hK₁ : IsCompact K₁) (hK₁i : K₁ ⊆ range (i ∘ j₁)) [Nonempty M] [Nonempty N₀] [Nonempty N₁] :
103:     ∃ (r : ℝ) (readout : CobordismFixedBoundaryFeatures E W × E → W),
104:       0 < r ∧ ContDiff ℝ ∞ readout ∧ FullFibreReadoutNatural readout ∧
105:       (∀ f ∈ KF, fiberDerivative readout (f, 0) = f.2.2 ∧ readout (f, 0) = f.2.1) ∧
106:       ∀ (center : C(Square, M)) (A : C(Square, E →L[ℝ] W))
107:         (e : ∀ q, E ≃L[ℝ] TangentSpace I (center q))
108:         (_hA : ∀ q v, A q v = mfderiv I 𝓘(ℝ, W) i (center q) (e q v))
109:         (_hF : ∀ q, cobordismFixedBoundaryFeature i center A q ∈ KF)
110:         (_h₀ : ∀ s, i (center (s, chordStart)) ∈ K₀)
111:         (_h₁ : ∀ s, i (center (s, chordFinish)) ∈ K₁),
112:         ∃ T : CobordismFixedBoundaryCompactTube i j₀ j₁ center A,
113:           T.radius = r ∧ T.smoothReadout = readout := by
114:   let e₀ := compAmbientEmbedding i j₀
115:   let e₁ := compAmbientEmbedding i j₁
116:   have he₀ : ⇑e₀ = i ∘ j₀ := coe_compAmbientEmbedding i j₀
117:   have he₁ : ⇑e₁ = i ∘ j₁ := coe_compAmbientEmbedding i j₁
118:   -- the compact set of positions
119:   let KX : Set W := (fun f : CobordismFixedBoundaryFeatures E W ↦ f.2.1) '' KF
120:   have hKX : IsCompact KX := hKF.image (continuous_fst.comp continuous_snd)
121:   have hKXi : KX ⊆ range i := by
122:     rintro _ ⟨f, hf, rfl⟩
123:     obtain ⟨x, hx, -⟩ := hKFact f hf
```

## JainFirst/Floer/V4/PairExistence/SpatialStripUniformValue.lean

SHA256 4ad1a36ba32cf3b698d733fb07a90645dec3d748e40897385cda6ea2f2d9a1be

```lean
1: module
2: 
3: public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
4: import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
5: import all JainFirst.Floer.V4.PairExistence.StripTubeValueReader
6: 
7: /-! The actual value readers have a bound independent of the varying
8: brane trace planes and of the length of a splice. -/
9: 
10: public noncomputable section
11: 
12: open Filter Function Manifold MeasureTheory Metric Set TauCeti
13: open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology ZeroAtInfty
14: 
15: namespace JainFirst.NativeInterface.V2.SpatialStripTube
16: 
17: open JainFirst.Floer
18: 
19: set_option backward.isDefEq.respectTransparency false
20: set_option maxHeartbeats 2500000
21: 
22: variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
23:   [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
24: 
25: local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
26: local notation "Point" => (ℝ × ℝ)
27: 
28: /-- The literal weighted Sobolev value bound is uniform over moving
29: trace spaces. It gives a uniform genuine nonlinear chart radius in the
30: completed norm once a common finite-dimensional fibre radius is known. -/
31: theorem exists_uniform_spatialStripTube_value_norm (δ : ℝ) (hδ : 0 ≤ δ) :
32:     ∃ C > (0 : ℝ), ∀ (P : Bool → ℝ → Submodule ℝ E)
33:       (T : SpatialStripTube I (M := M) δ P), ‖T.fullBoundedValue‖ ≤ C := by
34:   obtain ⟨C,hC,hPoint⟩ := exists_growingStrip_value_bound (E := E) δ hδ
35:   refine ⟨C+1,by positivity,fun P T ↦ ?_⟩
36:   let W := StripW1p δ P 4
37:   let Q : Set W := {v | ‖T.fullBoundedValue v‖ ≤ (C+1)*‖v‖}
38:   have hClosed : IsClosed Q := isClosed_le (T.fullBoundedValue.continuous.norm)
39:     (continuous_const.mul continuous_norm)
40:   have hSub : range (representedInclusion δ P) ⊆ Q := by
41:     rintro _ ⟨u,rfl⟩
42:     let v := representedInclusion δ P u
43:     let ξ := u.val.1
44:     have hξ : ContDiffOn ℝ ∞ ξ closedStrip := u.property.1
45:     have hJet : (v.val : Point → E × E × E) =ᵐ[volume.restrict openStrip] stripJet δ ξ :=
46:       u.property.2
47:     apply (BoundedContinuousFunction.norm_le (mul_nonneg (by positivity : 0 ≤ C+1) (norm_nonneg _))).2
48:     intro z
49:     rw [T.fullBoundedValue_apply,T.value_smooth ξ v hξ hJet]
50:     exact (hPoint ξ v.val (hξ.of_le (by simp)) hJet _ (closedStripValuePoint z).property).trans
51:       (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
52:   exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
53:     closure_minimal hSub hClosed (denseRange_representedInclusion δ P v)
54: 
55: end JainFirst.NativeInterface.V2.SpatialStripTube
```

## JainFirst/Unconditional/ContinuationJets/CentralMoving.lean

SHA256 b78ffff7ad4c62aaa479835e0d6c87b89fd6c8c69115ddf55caecbcdc8dd9a7a

```lean
95:   let w (n : ℕ) := inversePhysicalSourceGraph W forward (stripMap (u n).map)
96:   let wLim := inversePhysicalSourceGraph W forward v
97:   let P : R2 × M → M := fun q ↦ (G q).2
98:   have hP : ContMDiff IG I ∞ P := contMDiff_snd.comp G.contMDiff
99:   have he : Isometry ιg :=
100:     isometry_id.prodMap (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry F)
101:   have he' : IsImmersion IG 𝓘(ℝ, R2 × Y) ∞ ιg :=
102:     source_graph_embedding_isImmersion (cobordismFixedBoundary_fullAmbientInclusion F).isImmersion
103:   have hw (n : ℕ) : ContMDiffOn IR IG ∞ (w n) Floer.closedStrip :=
104:     inversePhysicalSourceGraph_smooth W forward (u n).smooth
105:   have hvG : ContinuousOn wLim Floer.closedStrip :=
```

## JainFirst/Unconditional/ContinuationHomotopySmallEnergy/FamilyCentral.lean

SHA256 1267a4e53f6e57a0417af3cba911b77ed6a48a9c11d73296cc4b28175d783e0e

```lean
83:   let KG := parameterGraphCarrier W κ hκ A S K
84:   have hKG : IsCompact KG := parameterGraphCarrier_isCompact W κ hκ hA hS hK
85:   let AP : Set R2 := (fun a : ℝ ↦ (a,0)) '' A
86:   have hAP : IsCompact AP := hA.image (continuous_id.prodMk continuous_const)
87:   have hH (p : R2 × (R2 × M)) (v : TangentSpace Ig p.2) :
88:       (J.tangentEndomorphism p v).1 = (-v.1.2,v.1.1) :=
89:     parameterGaugedStructure_horizontal W κ hκ hf D p.1.1 p.2 v
90:   have hV (p : R2 × (R2 × M)) (_hp : p ∈ AP ×ˢ KG)
91:       (v : TangentSpace I p.2.2) (hv : v ≠ 0) :
92:       0 < (form).eval₂ p.2.2 v (J.tangentEndomorphism p (0,v)).2 :=
93:     parameterGaugedStructure_vertical_tame W κ hκ hf D p.1.1 p.2 v hv
94:   obtain ⟨Cbase,hCbase,hT⟩ := exists_uniform_graph_taming form J hH (hAP.prod hKG) hV
95:   let Ω := (graphPlaneForm Cbase hCbase.ne').prod form
96:   have hΩ : Ω.IsNondegenerate := (graphPlane_nondegenerate Cbase hCbase.ne').prod hf
97:   have hTame (a : ℝ) (ha : a ∈ A) (p : R2 × M) (hp : p ∈ KG)
98:       (v : TangentSpace Ig p) (hv : v ≠ 0) :
99:       0 < Ω.eval₂ p v (J.tangentEndomorphism ((a,0),p) v) :=
100:     hT ((a,0),p) ⟨⟨a,ha,rfl⟩,hp⟩ v hv
101:   let jG₀ := Prod.map (graphBoundaryLine 0) j₀
102:   let jG₁ := Prod.map (graphBoundaryLine 1) j₁
103:   have hG₀ : hΩ.IsLagrangianEmbedding (𝓘(ℝ).prod I₀) jG₀ :=
104:     graphProductLabel_isLagrangian Cbase hCbase.ne' 0 hf hj₀
105:   have hG₁ : hΩ.IsLagrangianEmbedding (𝓘(ℝ).prod I₁) jG₁ :=
106:     graphProductLabel_isLagrangian Cbase hCbase.ne' 1 hf hj₁
107:   have hig : ContMDiff Ig 𝓘(ℝ, R2 × Y) ∞ ιg :=
108:     (contMDiff_fst : ContMDiff Ig Ib ∞ (Prod.fst : R2 × M → R2)).prodMk_space
109:       ((ι).contMDiff.comp contMDiff_snd)
110:   obtain ⟨δg,hδg,Cg,hCg,hgrad⟩ := exists_compact_family_holomorphic_gradient hΩ
111:     (hig.of_le (by simp)) (IsEmbedding.id.prodMap (ι).isEmbedding) J hG₀ hG₁
112:     (graphProductLabel_closed 0 hc₀) (graphProductLabel_closed 1 hc₁) hA hKG hTame
```
