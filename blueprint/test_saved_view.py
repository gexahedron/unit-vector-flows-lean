"""Saved viewport regression: stale pre-relayout coordinates must fall back to Fit."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import unittest

@unittest.skipUnless(shutil.which('node'), 'Node required for the pure viewer helper')
class SavedViewTests(unittest.TestCase):
    def test_only_coordinates_from_the_same_frozen_layout_are_restored(self):
        template=Path(__file__).with_name('template.html').read_text()
        helper=re.search(r"function restoredView\(value, layout\) \{.*?\n\}",template,re.S).group()
        script=helper+"\n"+"""
const assert = require('node:assert/strict');
// The screenshot's old free viewport predates the new arrangement.
assert.equal(restoredView('view=1284,2706,9695,6400','new-layout'),null);
assert.equal(restoredView('view=1284,2706,9695,6400&layout=old-layout','new-layout'),null);
// An ordinary status/evidence rebuild retains the same frozen-layout key.
assert.deepEqual(restoredView('view=1284,2706,9695,6400&layout=new-layout','new-layout'),[1284,2706,9695,6400]);
for(const value of ['view=1,2,-3,4','view=1,2,NaN,4','view=1,2,3'])
  assert.equal(restoredView(value+'&layout=new-layout','new-layout'),null);
"""
        subprocess.run(['node','-e',script],check=True,capture_output=True,text=True)

if __name__=='__main__':unittest.main()
