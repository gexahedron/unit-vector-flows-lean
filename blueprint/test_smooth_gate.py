"""Regressions for one continuous rounded arrow family across the blueprint."""

import unittest
from geometry import audit_geometry, assert_geometry, GeometryError, NS
from test_geometry import example, group


def styled_example(rounded=True):
    root, data, classification = example()
    root.set('data-arrow-geometry', 'atlas-quadratic-v1')
    for edge in root.iter(NS+'g'):
        if edge.get('class') == 'edge':
            edge.set('data-arrow-geometry', 'atlas-quadratic-v1')
    if rounded:
        group(root,'edge','a->c').find(NS+'path').set('d',
            'M100,135 L100,160 Q100,170 110,170 L340,170 Q350,170 350,180 L350,200')
        group(root,'edge','c->b').find(NS+'path').set('d',
            'M350,235 L350,290 Q350,300 340,300 L110,300 Q100,300 100,310 L100,330')
    return root, data, classification


class SmoothGateTests(unittest.TestCase):
    def test_valid_same_family_quadratic_paths_pass(self):
        report = assert_geometry(*styled_example())
        self.assertEqual(report['issue_counts'], {})
        self.assertGreater(report['arrow_geometry']['joins_checked'], 0)
        self.assertLess(report['arrow_geometry']['maximum_join_angle'], 1e-6)

    def test_a_sharp_elbow_cannot_claim_the_smooth_family(self):
        report = audit_geometry(*styled_example(rounded=False))
        self.assertIn('sharp_arrow_join', report['issues'])
        self.assertGreater(report['issues']['sharp_arrow_join'][0]['angle_degrees'], 89)
        with self.assertRaisesRegex(GeometryError, 'sharp_arrow_join'):
            assert_geometry(*styled_example(rounded=False))

    def test_mixed_arrow_families_are_rejected(self):
        root, data, classification = styled_example()
        group(root,'edge','a->c').set('data-arrow-geometry', 'old-cubic-route')
        self.assertIn('inconsistent_arrow_geometry', audit_geometry(root,data,classification)['issues'])

    def test_legacy_unstyled_small_graph_is_still_supported(self):
        self.assertEqual(assert_geometry(*example())['issue_counts'], {})

    def test_a_disconnected_path_cannot_claim_the_same_family(self):
        root, data, classification = styled_example()
        group(root,'edge','a->c').find(NS+'path').set('d',
            'M100,135 L100,160 M120,170 L340,170 Q350,170 350,180 L350,200')
        self.assertIn('inconsistent_arrow_geometry',audit_geometry(root,data,classification)['issues'])


if __name__ == '__main__':
    unittest.main()
