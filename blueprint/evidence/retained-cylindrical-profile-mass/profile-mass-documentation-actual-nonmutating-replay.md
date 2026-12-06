# Actual documentation application: nonmutating replay verification

**PASS — all four generated documents are byte-identical to the current repository documents; exactly nine reviewed spans changed.**

This is a later read-only verification of the already-applied update. It does **not** claim to recover the original `--apply` stdout or to perform another application. The verifier called the frozen helper’s `plan()` exactly once on originals extracted from the committed Git tree, using the actual independent PASS and actual integrated blueprint counts. It invoked neither application nor preview mode and wrote only to private staging/evidence outside the repository.

## Exact inputs

- Original Git commit: `c267ca61d2fef7dc86d6ed5c78e1caaa07dd7df9`.
- Original Git tree: `549a9e71e89db0e1063126b2d4ce9e82f88f1a02`.
- Frozen documentation helper SHA256: `f72adfb2cd28da605b3bee8a92fc279fb38c3f7f6bf973371fb48d5c7ff68b09`.
- Actual independent acceptance SHA256: `dcf2ffd0b2a9ece6955461300c0b2ed1b6471a8a32d8e5970ee144b28847a43f`.
- Hosted run: `47664619803`; artifact: `15999569257`.
- Actual integrated counts: **608 actions, 1,408 arrows; 510 Formalized, 96 Open, 2 Conditional**.
- Private replay staging: `/tmp/jain-606cb51aed47-build/documentation-actual-nonmutating-replay-74v854w8`.

## Four exact file comparisons

| Document | Original committed SHA256 | Generated and current SHA256 | Changed spans |
|---|---|---|---:|
| `README.md` | `e01c1bc24ef1a6fba7db250face17ae8397b2da9c09270ce59307698b874ad56` | `e8770f127bbfb14ba2d657b78fba055b1c0820d915315d9367d125d23d3340c5` | 2 |
| `blueprint/README.md` | `75169cab64181f130d6b5769259f41be460d05983f88f7044fb746d67dfb1b8e` | `00cf61ff0ad14d2f70cc00ebd4c92d895f91e3f45ca81229a56e6119e9d04f9b` | 2 |
| `leftover_plan.md` | `079315aa027280e10b1f5f94739b3b9bedae7277d422d5dd7040812baf33397f` | `201a95c0738e408e124fd9020eb1c75490321aed2215e581e09d3bebf542e5c1` | 4 |
| `blueprint/coordination.md` | `5ad13623d46b60374f03ed498288e409150d096e1a56242eeac3a99c871c47f8` | `57e39349b0c540710d8485517ac3defca5c43415ec277dc56315ef8831b05ce6` | 1 |

## Nine exact reviewed spans

| Document / anchor | Before SHA256 | After SHA256 |
|---|---|---|
| `README.md` — readme_cross | `2eeaadf8c38769f2f2a8c0bce028840e04434d028dc376bd50e577a069b69f06` | `8253c94253caef06b95f3767236d2d42e6cb9a1030c054a3100cebacad15e3e0` |
| `README.md` — current counts | `f1e70d67aed18db9c27bedf8b03cbf706db66077f55bda1cbd4895d48f31d8d5` | `055b8175cdabaf6ec3b3923cf07b719df2b09d6bb2e714a2a1a84fc01c970331` |
| `blueprint/README.md` — current counts | `808056108602a6d7a9426be26af30e34c26de1b57d00736b5ec3cd784cb6f0d9` | `f59a8ac1223f2473226923077baf8e030448eb23b1d501d113598c244d0ad767` |
| `blueprint/README.md` — blueprint_cross | `6249a39fcaaaa35a009b60e1471c0959a6bd76cae0d19b8f805cd6bc70b41153` | `378aaecf0003edddbf468e03430d4e22b60843f2d8d9da7d42312cb7aabe992c` |
| `leftover_plan.md` — current counts | `f3475680f1cfbe9892ec26abd3d332b45f914085fed4de3058528748d0f5f743` | `bec7fecd953a439a289abc44e37a7fcf43bc415af2f13f1aabed86d9b0b9e001` |
| `leftover_plan.md` — section 5 heading | `f7891483d34dd8c6a9c561611d52b75ec04f8cfa5c8d360d970df297d2bf7019` | `ae0a76f729f7db40261a20a8730716293c7710febb544f8e3e9a330410e50e20` |
| `leftover_plan.md` — leftover_mass | `79c064a4f102a738fc475c269ec6a019bbd37189a04bd03d960ab29dbfcabbc7` | `be6748f91720a3f9390a5118bcb965d5154ffc41c659293c8c46ed8e3e3b5f0f` |
| `leftover_plan.md` — leftover_rigid | `4dfa7d2ec818c7fdac9c9f2e1376d0648ee0e81d1eb76bbd4f0d0d4e441cd03c` | `c7b5f8a6ff546909de1c8a0eabd52fd5e0970d820b26b357878e18c5ecfea574` |
| `blueprint/coordination.md` — coordination_claim | `22e5d2419830dd5a37fcb629bfd658448849aef9383d382b296f9cc8f71646b7` | `8bba38c560d1120e51e679b7744e6e9669dc333afc635dfa7b88c00e26c15c54` |

## Preservation and scope

The verifier independently located each recorded before/after span by its exact digest, required nine distinct nonempty edits in the same order, and compared every intervening and trailing byte region. Every region outside those nine spans is identical. This preserves other contributors’ claims and historical paragraphs outside the reviewed edits. The JSON receipt records byte offsets and hashes of every preserved region.

The actual helper’s `accepted_state()` checked the integrated independent PASS, accepted proof/configuration inventories, six strict checks, integration evidence, manuscript source/PDF, required action statuses, finite-chord prerequisite, and agreement of the live counts with the source audit and frozen lock. The counts and all four current documents were checked again at the end. No proof file, mathematical status, coordination paragraph outside the reviewed span, or repository file was written by this replay.

This receipt addresses only the concrete documentation-application gate. It adds no new proof tests or mathematical acceptance claim.
