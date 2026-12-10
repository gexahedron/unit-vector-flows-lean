# Independent replay review for the inactive d855 proposal

The exact replay capsule is integration-candidate-d855dd8b/replay-capsule.json, 21,247 bytes, SHA25602b227fa907ca219b86bbcb236bef680d0808cfac1fb94f7028781ea2792f839. It binds immutable main d855dd8be64e623de20c7cb925f95946f21bb452 and the six files already independently reviewed in integration-d855-referee.md.

The replay helper remains byte-identical to its previously reviewed source, SHA256349d6070e9a6146c4aa1a96bc7751ad3ac4bb006d095b496ac8e9cb07e1c5a02. I ran that exact helper once with this capsule into a newly created temporary directory, with Git optional locks and lazy fetch disabled. Every reconstructed output matches the complete bytes and SHA256 of the independently reviewed d855 candidate. The temporary directory was then removed.

Checkout HEAD, index hash, and all six active blueprint-file hashes remained unchanged. No Lean, builder, proof acceptance, source activation, or live status promotion occurred.

The complete independent receipt is integration-d855-replay-independent.json, SHA256c0547da07f4eaf2d3f1c7dcf78f066e2afa897b60225d161fcb2758cd593bcaa. This confirms exact inactive reconstruction only; the compiled proof, final evidence, and actual blueprint-build gates remain in force.
