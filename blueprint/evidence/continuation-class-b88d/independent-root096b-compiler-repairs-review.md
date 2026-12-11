# Independent source review: four root096b compiler repairs

Status: PASS for the exact source deltas and intended proof contracts; execution of the repaired sources remains pending.

Reviewed by /root/paper_audit. Repository gexahedron/unit-vector-flows-lean. Source run 48673670664, job 149605985880, exact head 096bbff013733c69b0d5287b495d9f922da859d1. Complete primary diagnostic packet 2186369d2da5426286cb33889080abc85e0db392; raw SHA256 cc2a54d297fbfff44e495a76172103313553e96c83cce96dddfde0b9f835af83. There was no fresh phase in that failed run.

I fetched all eight complete source blobs and read the complete primary diagnostic blocks. The four exact changes below address those diagnostics, without weakening a premise or changing a conclusion. All public declaration headers and all axiom guard blocks are byte-identical between each old/new pair. No proof controls, imports, declared names or declaration kinds change.

1. OriginalRootBoundaryProbeLimit adds `classical` to the existing proof, supplying the finite-set filter decision, and explicitly unfolds the local half-plane membership in hξ before the existing scalar imaginary-part simp. This keeps the same original signed coordinate and same ξ; no new geometric fact is asserted.
2. OriginalRootInteriorJunction removes elimination of an existential Prop while constructing a data record. The record's inner-ray field is itself exactly that existential Prop, so the proof uses hRays.inner directly. It does not choose, change or omit a ray, radius or witness; the two record map fields remain literal original functions.
3. OriginalRootOrderedSources replaces Function.comp_apply by Function.comp_def in exactly four existing simpa lists. The failed goals compare a composed real-valued function with its eta-expanded lambda; the latter lemma opens the entire function rather than only an already applied term. The original selected centers, outer/hole widths, and selectors are unchanged.
4. OriginalMixedRootProbeRegimes makes the existing refined-packing scale readback explicit with change and constructs the complex-strip membership from the same physical closed-strip membership. Both become the identical imaginary-coordinate Icc statement; no source-domain enlargement, clock change or additional premise occurs.

Exact blobs, hashes and full line deltas:

```json
[
  {
    "name": "OriginalRootBoundaryProbeLimit",
    "old": "35937ac1ade51c8fecd1c8cb21f2a9e4520dc95e",
    "next": "4dd0ce4480e372dfcf3cbc2d230aa3d2f90ace26",
    "old_sha256": "209e4ba7508717787f717820c053824bdbd9ff9b8a00d3665035c9c8c59964c8",
    "new_sha256": "3647f08134e686f1f8072dab175ff197e6312261fed04c0d1fa69cc2c28ba344",
    "changes": [
      {
        "i": 147,
        "j": 147,
        "old": [],
        "next": [
          "  classical"
        ]
      },
      {
        "i": 271,
        "j": 272,
        "old": [],
        "next": [
          "      change 0 ≤ (ξ n).im at hξ"
        ]
      }
    ]
  },
  {
    "name": "OriginalRootInteriorJunction",
    "old": "323be0e10f90c125e80631e9acc21fa86c3cb2d5",
    "next": "62fceb2e4ee37eb2409cb6852dbb2f9668dda444",
    "old_sha256": "cd84ba50ceffb652bf4fb0272c017f40bd88ea5e5295a9868167906bfd4ffa19",
    "new_sha256": "f5e3a0de9f6bf848e28c379cad2a1ab5ad6d60a2ae3803898af99337f9fadae4",
    "changes": [
      {
        "i": 265,
        "j": 265,
        "old": [
          "    obtain ⟨b,hb⟩ := hRays.inner"
        ],
        "next": []
      },
      {
        "i": 269,
        "j": 268,
        "old": [
          "      ⟨1,one_pos,fun t ht ↦ hRays.outer t ⟨ht.1,ht.2.le⟩⟩,⟨b,hb⟩⟩"
        ],
        "next": [
          "      ⟨1,one_pos,fun t ht ↦ hRays.outer t ⟨ht.1,ht.2.le⟩⟩,hRays.inner⟩"
        ]
      }
    ]
  },
  {
    "name": "OriginalRootOrderedSources",
    "old": "b7c0b7ce95d6e287297c21f36c0d0c84ff4521ef",
    "next": "d505d09c5ed39f774986aad3a7a3cc5c4078501c",
    "old_sha256": "915e22ab516db293fa67159a010c417213dd3fb76d870ac34cdca1503d08a247",
    "new_sha256": "65a9ed2fa62a17606e2c17d4a31f512fe443a89880f69028e986393042328725",
    "changes": [
      {
        "i": 130,
        "j": 130,
        "old": [
          "    simpa only [V.bands.last,Function.comp_apply] using hC0.comp V.bands.strict.tendsto_atTop"
        ],
        "next": [
          "    simpa only [V.bands.last,Function.comp_def] using hC0.comp V.bands.strict.tendsto_atTop"
        ]
      },
      {
        "i": 133,
        "j": 133,
        "old": [
          "    simpa only [V.bands.last,hVOuter,Function.comp_apply] using"
        ],
        "next": [
          "    simpa only [V.bands.last,hVOuter,Function.comp_def] using"
        ]
      },
      {
        "i": 199,
        "j": 199,
        "old": [
          "    simpa only [V.bands.last,Function.comp_apply] using hC0.comp V.bands.strict.tendsto_atTop"
        ],
        "next": [
          "    simpa only [V.bands.last,Function.comp_def] using hC0.comp V.bands.strict.tendsto_atTop"
        ]
      },
      {
        "i": 202,
        "j": 202,
        "old": [
          "    simpa only [V.bands.last,hVOuter,Function.comp_apply] using"
        ],
        "next": [
          "    simpa only [V.bands.last,hVOuter,Function.comp_def] using"
        ]
      }
    ]
  },
  {
    "name": "OriginalMixedRootProbeRegimes",
    "old": "7e92850c020e0d4608f520097c655ca6ce09fc62",
    "next": "593e9af49aa99bdee71e0e17629a00687071a662",
    "old_sha256": "c415dce6003aa7f18edaa9cb2e22fad7274073134403ba1eb953212a20a8b342",
    "new_sha256": "d1c18a3943eabffc1667db9408f9634ab1da6324e295c2b21e2ed06170e06664",
    "changes": [
      {
        "i": 181,
        "j": 181,
        "old": [],
        "next": [
          "    change Tendsto (fun n ↦ |P.scale inner (ξ n)|) atTop (𝓝 0)"
        ]
      },
      {
        "i": 365,
        "j": 366,
        "old": [],
        "next": [
          "  have hStripC : ∀ᶠ n in atTop,(probe ∘ refineProbe) n ∈ complexStrip := by",
          "    filter_upwards [hRefine.tendsto_atTop.eventually hStrip] with n hn",
          "    change (probe (refineProbe n)).im ∈ Icc (0 : ℝ) 1 at hn ⊢",
          "    exact hn"
        ]
      },
      {
        "i": 370,
        "j": 375,
        "old": [
          "    (hRefine.tendsto_atTop.eventually hStrip) (hRefine.tendsto_atTop.eventually hPos)"
        ],
        "next": [
          "    hStripC (hRefine.tendsto_atTop.eventually hPos)"
        ]
      }
    ]
  }
]
```

This receipt is bounded to the compiler repairs and carries forward the earlier independent mathematical source reviews. It does not claim a successful rerun, a fresh audit, or full action closure.
