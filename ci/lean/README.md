# Contribution manifests

Each small proof PR can add one uniquely named JSON file under contributions/.
The manifest names one action, its implementation roots and its exhaustive audit
roots. A later PR gets its own manifest. Keep independent actions independently
mergeable instead of expanding one chat indefinitely.

Example (replace these module names with actual files):

~~~json
{
  "action": "the-existing-blueprint-action-id",
  "roots": ["JainFirst.Native.YourConstruction"],
  "audits": ["JainFirst.Native.YourConstructionAudit"]
}
~~~

The planner also includes every changed tracked Lean source: the manifest cannot
hide a modified module. Configuration changes, the umbrella, or deleted modules
require a whole-project build. See ../../docs/build-cache.md for the commands.

A manifest declares build scope. It does not certify that an audit is exhaustive
or that the full mathematical action has been proved; those reviews remain
required.
