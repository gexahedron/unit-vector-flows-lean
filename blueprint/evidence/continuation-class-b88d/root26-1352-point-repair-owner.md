# Owner: exact original root-point transport after1352

## Observed compiler failure

- Executed source/head:1352e13a33e9e0c3e87d50952c400b18fd70e317.
- Run48695749687/job149682317045.
- Complete diagnostic packet670513b5147c254faedda0fabd278cf174fd1b76.
- Complete rawSHA256fe52f4eb0546dee1ae33315aecf463eeea0bd213def50fb004230504437af81f;265079UTF8bytes.
- Only primary error:OriginalAllRootExteriorJunction line159. The later line170 clock readback now compiles. The two guard failures are consequences of this failed theorem elaboration; no strict fresh phase ran.

After simplification, the two sequences in line159 are identical, including the fully expanded initial/extra/tau/kappa clock. The sole remaining difference is the limit point: L.symm(root.snd.val) versus L.symm((X.chosen.payload.root inner).snd.val).

## Exact source-only correction

- Root before7fd6550873878554ca45f1c1b2da50ca63ab080d.
- Root after083b2c921f58bb6d74ea863049d0a367e554453a.
- Compact copied source beforebc0e4eec8403c89df40db9a2056602b05cd412ae.
- Compact copied source afterd0f31d7a3b5c8ae9b441c5253e7b3c6fa3d39098.

In hAtInner only, explicitly rewrite the goal with the existing exact root-label equality hLabel, then retain the clock normalization. The complete replacement is:

    simpa only [hLabel,sel,Function.comp_def] using hAt.comp hκ.tendsto_atTop

by

    rw [hLabel]
    simpa only [sel,Function.comp_def] using hAt.comp hκ.tendsto_atTop

The equality is already returned by the actual same-label nearest-root selector and already feeds the full-cut family hypotheses. This transports the existing point in the goal before simplifying the same sequence; no limit, root, selection, physical coordinate or map is changed.

I verified full-file forward and reverse equality for this single proof block in both files. Every public statement, guard, import and option is unchanged. The second simpa at hLimit' stays exactly as successfully compiled. The compact copy is preventive propagation of the demonstrated identical proof shape, not a new observed compact compiler failure. Both files are isolated immutable blobs awaiting independent review and compilation; no branch was changed.
