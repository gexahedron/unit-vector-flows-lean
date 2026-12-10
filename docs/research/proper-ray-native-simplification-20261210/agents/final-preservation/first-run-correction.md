# First-run checker configuration corrections

The original run passed43 of45 checks. Its two failed checks were configuration errors, not candidate preservation defects: three explicitly authorized documentation paths were omitted from the permitted publication list, and the application receipt was mistakenly assigned the packet summary byte hash. The receipt is instead reconstructed from the pinned summary output inventory, immutable baseline, and explicit no-compilation/no-proof-acceptance flags. Its complete JSON content is now checked.

The exact original verification/report/config/status files are preserved as `first-run-*`. No graph, source, archive, producer record, layout or render was changed. Every independently frozen mathematical fingerprint, ancestor gain and allowed source pin remains unchanged.
