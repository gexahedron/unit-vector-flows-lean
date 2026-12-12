"""Exercise the shared graph handlers with touch pointers, independent of screen size."""
from pathlib import Path
import shutil
import subprocess
import unittest


@unittest.skipUnless(shutil.which("node"), "Node required for the viewer handlers")
class PinchTests(unittest.TestCase):
    def test_pinch_tracks_midpoint_and_resumes_pan(self):
        template = Path(__file__).with_name("template.html").read_text()

        def extract(start, end):
            return template[template.index(start):template.index(end, template.index(start))]

        setup = """
const assert = require('node:assert/strict');
const handlers = {}, captured = new Set();
const graph = {
  addEventListener(name,fn) { handlers[name]=fn; },
  setPointerCapture(id) { captured.add(id); },
  hasPointerCapture(id) { return captured.has(id); },
  releasePointerCapture(id) { captured.delete(id); },
  classList:{add(){},remove(){}},
};
const window=graph;
const viewport={left:8,top:200,width:360,height:600};
const initial=[0,0,12000,9000];
let box=[...initial], drag=null, moved=false, pointer=null;
let movingCamera=false, settleTimer=null, saved=0;
function freeView(){ saved++; }
function clearTabFocus(){}
function highlightArrows(){}
function updateHover(){}
function redraw(){}
function requestDraw(){}
"""
        handlers = (
            extract("function viewScale()", "function viewCamera()")
            + extract("function localPoint(", "document.getElementById('fit')")
            + extract("const contacts =", "window.addEventListener('blur'")
        )
        checks = """
function finger(name,id,x,y) {
  handlers['pointer'+name]({pointerId:id, clientX:x, clientY:y, pointerType:'touch',
    button:0,buttons:1, target:{closest(){return null;}}, preventDefault(){}});
}
const at=(x,y)=>localPoint({clientX:x,clientY:y});
const close=(a,b)=>assert(Math.abs(a-b)<1e-7);
const anchor=at(180,420);
finger('down',1,130,420);finger('down',2,230,420);
finger('move',2,300,460);finger('move',1,100,460);
close(box[2],6000); close(box[3],4500);
close(at(200,460).x,anchor.x); close(at(200,460).y,anchor.y);
const zoomed=[...box];
finger('up',2,300,460);
assert.deepEqual(box,zoomed);
finger('move',1,115,480);
close(at(215,480).x,anchor.x); close(at(215,480).y,anchor.y);
finger('up',1,115,480);
assert(moved); assert.equal(captured.size,0); assert.equal(saved,1);
finger('down',3,90,420);finger('down',4,290,420);
finger('move',4,90,420);
close(box[2],initial[2]*2);
finger('cancel',4,90,420);
assert.equal(contacts.size,0); assert.equal(captured.size,0);
finger('down',5,140,430);finger('up',5,140,430);
assert(!moved);
"""
        subprocess.run(["node", "-e", setup + handlers + checks], check=True)


if __name__ == "__main__":
    unittest.main()
