# Scoped render trigger refinement

The renderer helper and its guards are unchanged. The workflow excludes this contribution's evidence folder from the broad blueprint path trigger, then explicitly includes render_blueprint.py as before. Actual milestones, frozen structure/layout/lock, source-audit metadata and the workflow still trigger the normal render. This prevents each saved compiler failure or review note from scheduling another redundant baseline render. The workflow remains read-only and the exact normal renderer command is unchanged.

Workflow SHA256: c918eb8aad0135e4cddea0290941641f4a5a94962ecc30861c3171904ad9c136.

This is an operational trigger change, not a proof acceptance, source-audit exception, or blueprint status change. Root reviewed the single added negative path rule and its ordering before the existing explicit helper inclusion.
