# Forest I11 bounded inventory binding

The two paired source repairs are bound to exact I10 input SHA256 `ebf11d8dc6a72033f3438c477303a95af25733eb4c7bbedb029bfbea69f654aa` (565015 UTF-8 bytes). This is source preparation for the observed tenth normal-build failure, not compiler acceptance.

## Immutable layer

- Delta: `0130e7dfefdc4ce53c7f9f12ed7676f52f10970a`.
- Pure resolver: `2b2edbd74048320c23ee77744af395e9299e7aae`.
- Replay: `a2254c63c4a5e32ab8c29ca21c6425afd4418709`.
- Effective output: SHA256 `cc6aca079b48a818975288143ae983c74fb68e181ddc902b59ce9117cf4efdd1`, **572334 UTF-8 bytes**, with **506051 implementation source bytes**.

The resolver output equals a separately assembled expected inventory. Restoring the two prior module records, canonical public records, count/status/base fields and removing the two new historical fields reproduces the complete input serialization exactly.

## Source and contract binding

ActualCollaredForestClassTransfer changes from `664667e724736b88041fa9ceaab43bdef6ab57c3` to `8fd2f1b65fbd1df33cae6de192a437ae1ccd6f5f`: 13211 UTF-8 bytes and245 physical lines. Its two public headers honestly change only the four lower-containment proof arguments; the private helper and two proof-local uses remain unchanged. Source pairing is `be7ff3668a8c2b8e0b1d21f8bba65d2ad2747f7c`, against root owner `7f0ec27685abd4ee9cc278c6ba0d7df3fc30bbbf`.

OriginalCompleteLevelReadback changes from `3b376bb4fc005047de0058327c5fc5487f837dff` to `80a6e6b7a975dc4c933af91fe697c3095fdfefd6`: 17990 UTF-8 bytes and347 physical lines. Its six complete public headers remain unchanged. Source pairing is `49214ecf2cc30920fc3e9c56cc4b4119ce095d27`, with owner `4dfd492f3d80d9c3eab53f30223c1f1633029b52` and machine `275a76c917bdc6ef374a9e33f4b39343635fa262`.

Both source identities, UTF-8 hashes, byte counts and line counts were recomputed. All eight full public headers were located at their actual source positions. Physical line counts exclude the trailing empty item produced by splitting a terminal LF.

Exactly eight canonical public source references and five declaration positions are rebound, with the same positions in nested module records. Exactly two full header strings/hashes change. All other136 public headers, all34 material records/bodies/positions, the20 generated-state obligations, other43 owner records, imports/modes, public names/kinds/order, and prior history remain exact. Scope remains **45 /138 /34 /20 /46**.

## Execution and controls

The failed source is `ab032605500ac96953a5298c1623e024cde9fcb9`, run48829111173/job150138350045. The layer binds complete packet `27cfa777ad57635a4370400be1fdac704689b056`, canonical raw manifest `70b4d94a5f52164b396746e94d68115313ceb43c`, execution/cache receipt `d4f8273fc0c07530003e85a211a3cc062fbd45c6`, and root review `7917e6a806d1ea67097f553c7525315579b14334`. No strict driver or audit was reached.

Historical control objects are preserved. A separate actual source/control receipt must bind audit349ef, the unchanged manifest/material selectors/validators and the prepared launcher `a6e3343ecd564f26ccc87ee13ade306a8c897f58` (paired `95c154a29097eae2d7dfa401a1f3793db2122ba3`).

The expanded inventory remains in memory only. No graph traversal, fixture expansion, source/ref mutation or acceptance claim is made by this metadata layer. The action remains Open.
