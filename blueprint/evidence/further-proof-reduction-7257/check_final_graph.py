"""Independent read-only review of the recovered eleven-action integration."""
import collections
import hashlib
import json
import subprocess
from pathlib import Path

REPO = Path('/tmp/jain-simplify-7257/repo')
OUTPUT = Path('/tmp/jain-simplify-7257/recovered-reviews')
BASE = subprocess.check_output(['git', 'rev-parse', '0de5c122'], cwd=REPO, text=True).strip()


def baseline(path):
    return json.loads(subprocess.check_output(['git', 'show', BASE + ':' + path], cwd=REPO, text=True))


def current(path):
    return json.loads((REPO / path).read_text())


def ancestors(nodes):
    memo, visiting = {}, set()

    def visit(identifier):
        if identifier in memo:
            return memo[identifier]
        if identifier in visiting:
            raise ValueError('Dependency cycle: ' + identifier)
        visiting.add(identifier)
        result = set()
        for parent in nodes[identifier].get('needs', []):
            if parent not in nodes:
                raise ValueError('Dangling prerequisite: ' + identifier + ' -> ' + parent)
            result.add(parent)
            result.update(visit(parent))
        visiting.remove(identifier)
        memo[identifier] = result
        return result

    for identifier in nodes:
        visit(identifier)
    return memo


def node_subtrees(tree):
    result = {}

    def visit(node):
        attributes = node.get('attributes', {})
        if 'node' in attributes.get('class', '').split():
            result[attributes['id']] = node
        for child in node.get('children', []):
            visit(child)

    visit(tree)
    return result


old = {node['id']: node for node in baseline('blueprint/milestones.json')['nodes']}
new = {node['id']: node for node in current('blueprint/milestones.json')['nodes']}
spec = current('blueprint/evidence/further-proof-reduction-7257/reduction-spec.json')
removed = set(spec['retireOpen'])
corrections = {
    change['id']: change
    for change in current('blueprint/evidence/further-proof-reduction-7257/continuity-contract-corrections.json')['changes']
}
old_ancestors, new_ancestors = ancestors(old), ancestors(new)
closure_differences = {
    identifier: {
        'missing': sorted((old_ancestors[identifier] - removed) - new_ancestors[identifier]),
        'extra': sorted(new_ancestors[identifier] - (old_ancestors[identifier] - removed)),
    }
    for identifier in new
    if old_ancestors[identifier] - removed != new_ancestors[identifier]
}
field_differences = {
    field: [identifier for identifier in new if new[identifier].get(field) != old[identifier].get(field)]
    for field in ['status', 'conditionalOn', 'witnesses', 'assumptions', 'statement']
}
conditional_checks = {
    identifier: {
        'full_record_identical': new.get(identifier) == node,
        'conditions_identical': new.get(identifier, {}).get('conditionalOn') == node.get('conditionalOn'),
    }
    for identifier, node in old.items() if node['status'] == 'conditional'
}
correction_checks = {
    identifier: {
        'before_equals_latest_baseline': change['before'] == old[identifier],
        'after_equals_current_record': change['after'] == new[identifier],
        'status_preserved': change['before']['status'] == change['after']['status'],
        'prerequisites_preserved': change['before']['needs'] == change['after']['needs'],
    }
    for identifier, change in corrections.items()
}
print('Checked active counts, closures, statuses, Conditional records and three corrections.', flush=True)

old_frozen, new_frozen = baseline('blueprint/frozen.json'), current('blueprint/frozen.json')
new_frozen_nodes = {node['id']: node for node in new_frozen['nodes']}
old_layout, new_layout = baseline('blueprint/frozen_layout.json'), current('blueprint/frozen_layout.json')
old_subtrees, new_subtrees = node_subtrees(old_layout), node_subtrees(new_layout)
layout_differences = [identifier for identifier in new_subtrees if new_subtrees[identifier] != old_subtrees.get(identifier)]
history = current('blueprint/atomic/history/further-proof-reduction-7257-before.json')['nodes']
if isinstance(history, list):
    history = {node['id']: node for node in history}
catalogue = {node['id']: node for node in current('blueprint/atomic/catalogue.json')['nodes']}
source_audit = current('blueprint/evidence/complete-source-audit.json')
decisions, old_decisions = current('blueprint/atomic/decisions.json'), baseline('blueprint/atomic/decisions.json')

required_parents = {
    'continuation-homotopies--end-breaking-coverage': [
        'continuation-homotopies--parameter-limit-energy',
        'continuation-homotopies--index-zero-boundary-classification',
        'continuation-homotopies--parameter-ordered-levels',
        'continuation-homotopies--parameter-chain-index-identity',
        'capped-weights--continuation-parameter-class-addition',
        'cylindrical-continuation-energy',
        'continuation-homotopies--end-breaking-physical-jets',
        'continuation-homotopies--end-breaking-native-continuity',
        'generic-topology--proper-ray',
        'continuation-homotopies--parameter-convergence-topology',
        'continuation-analysis--parameter-sections',
        'continuation-analysis--parameter-fredholm',
        'continuation-analysis--parameter-universal-onto',
        'continuation-homotopies--end-breaking-value-uniqueness',
    ],
    'continuation-homotopies--composition-coverage': [
        'continuation-homotopies--composition-native-continuity',
        'continuation-homotopies--composition-recovered-index',
        'continuation-homotopies--composition-physical-jets',
        'continuation-homotopies--parameter-convergence-topology',
        'continuation-homotopies--parameter-limit-energy',
        'continuation-analysis--parameter-sections',
        'continuation-homotopies--composition-value-uniqueness',
    ],
    'continuation-homotopies--weighted-boundary': [
        'continuation-homotopies--composition-coverage',
        'continuation-homotopies--end-breaking-coverage',
        'continuation-homotopies--parameter-convergence-topology',
        'continuation-analysis--identity-face-regularity',
        'continuation-analysis--parameter-sections',
        'continuation-homotopies--identity-face-count',
        'continuation-homotopies--parameter-weight-constancy',
    ],
    'capped-weights--continuation-parameter-class-addition': [
        'continuation-analysis--identity-face-regularity',
        'continuation-analysis--parameter-sections',
        'continuation-analysis--parameter-fredholm',
    ],
    'continuation-maps--one-dimensional-compactification': ['continuation-maps--breaking-coverage'],
    'pair-square--curved-identity': ['ordinary-low-dimensional-compactification', 'strip-gluing--broken-end-acceptance'],
    'pair-square--local-height-curvature': ['ordinary-low-dimensional-compactification', 'strip-gluing--broken-end-acceptance'],
}
inference_checks = {
    identifier: {parent: parent in new_ancestors[identifier] for parent in parents}
    for identifier, parents in required_parents.items()
}
checks = {
    'exactly_eleven_removals': len(removed) == 11 and set(old) - set(new) == removed,
    'no_added_active_nodes': not (set(new) - set(old)),
    'all_removed_were_open': all(old[identifier]['status'] == 'open' for identifier in removed),
    'all_ancestor_closures_equal_old_minus_removed': not closure_differences,
    'surviving_statuses_unchanged': not field_differences['status'],
    'conditional_hypotheses_unchanged': not field_differences['conditionalOn'],
    'all_twelve_conditional_records_identical': len(conditional_checks) == 12 and all(value['full_record_identical'] for value in conditional_checks.values()),
    'selected_witnesses_unchanged': not field_differences['witnesses'],
    'assumptions_unchanged': not field_differences['assumptions'],
    'exactly_three_disclosed_statement_corrections': set(field_differences['statement']) == set(corrections) and len(corrections) == 3,
    'correction_before_after_records_match': all(all(value.values()) for value in correction_checks.values()),
    'frozen_active_ids_match': set(new_frozen_nodes) == set(new),
    'frozen_prerequisites_match': all(new_frozen_nodes[identifier]['needs'] == new[identifier]['needs'] for identifier in new),
    'frozen_groups_unchanged': old_frozen['groups'] == new_frozen['groups'],
    'all_surviving_svg_node_subtrees_identical': not layout_differences,
    'exact_retired_svg_nodes_removed': set(old_subtrees) - set(new_subtrees) == {'node-' + identifier for identifier in removed},
    'svg_root_attributes_unchanged': old_layout.get('attributes') == new_layout.get('attributes'),
    'retired_records_exactly_archived': all(history.get(identifier) == old[identifier] for identifier in removed),
    'catalogue_active_records_match': all(catalogue.get(identifier) == node for identifier, node in new.items()),
    'source_audit_active_ids_match': set(source_audit['activeContracts']) == set(new),
    'root_unchanged': decisions['root'] == old_decisions['root'] == 'target',
    'retirement_decisions_preserve_only': all(decisions['nodes'][identifier]['action'] == 'preserve-only' for identifier in removed),
    'all_required_inference_parents_retained': all(all(value.values()) for value in inference_checks.values()),
}
files = [
    'blueprint/milestones.json', 'blueprint/atomic/catalogue.json',
    'blueprint/evidence/complete-source-audit.json', 'blueprint/frozen.json',
    'blueprint/frozen_layout.json',
    'blueprint/evidence/further-proof-reduction-7257/continuity-contract-corrections.json',
]
result = {
    'baseline': BASE,
    'baseline_method': 'git show at immutable upstream commit after host reset',
    'before': {'active': len(old), **dict(collections.Counter(node['status'] for node in old.values()))},
    'after': {'active': len(new), **dict(collections.Counter(node['status'] for node in new.values()))},
    'checks': checks,
    'passed': all(checks.values()),
    'retired': sorted(removed),
    'conditional_records': conditional_checks,
    'explicit_correction_checks': correction_checks,
    'field_differences': field_differences,
    'ancestor_differences': closure_differences,
    'layout_differences': layout_differences,
    'required_inference_parents': inference_checks,
    'sha256': {path: hashlib.sha256((REPO / path).read_bytes()).hexdigest() for path in files},
}
(OUTPUT / 'final-postintegration-graph-review.json').write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({'baseline': BASE, 'before': result['before'], 'after': result['after'], 'passed': result['passed'], 'failed_checks': [key for key, value in checks.items() if not value]}, indent=2), flush=True)
