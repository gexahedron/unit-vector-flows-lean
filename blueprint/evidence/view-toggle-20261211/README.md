# Blueprint view switch

The requested first-line header switch links the default Grouped view at index.html and the complete ungrouped Dependency tree at dependency-tree.html. Both offline pages share the exact same viewer JavaScript and enriched proof data: 633 nodes, 609 Formalized, 24 Open and all 1558 dependencies. There is no spanning-tree reduction or duplicated proof state.

The grouped SVG, frozen geometry, lock and area classification remain byte-identical to baseline 95b9e0366899223d17a7168e4e341e3021028da2. The independent tree cache is created explicitly with --refresh-tree-layout and reused in ordinary builds. Both views share status painting and the same quadratic arrow geometry, bottom exits/top entries and separated opposing lanes. The ungrouped view has no panel or area frames.

All 41 tests and 51 independent artifact checks pass. Both full SVG geometry audits report zero issues. Existing viewer JavaScript remains byte-identical, and the user's original local hover patch clean-applies to the new template. Offline SVG overview and conclusion detail were inspected directly. Browser interaction was not executed: local-file access is policy-blocked; no workaround was used.

No mathematical records, statuses, Lean sources, paper or pinned controllers are changed. Final actual-checkout sync must preserve the user's hover patch on the new template, rebuild both pages, and keep all 47 Lean drafts unchanged.
