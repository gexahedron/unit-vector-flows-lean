import Foundation
import PDFKit
import AppKit
var reports:[[String:Any]]=[]
var errors:[String]=[]
for arg in CommandLine.arguments.dropFirst() {
 guard let d=PDFDocument(url:URL(fileURLWithPath:arg)) else {errors.append("open failed: \(arg)");continue}
 var links=0,bodySelections=0,selectableNotes=0,pagesCopied=0
 for i in 0..<d.pageCount {
  guard let p=d.page(at:i) else {continue}
  if p.numberOfCharacters>0 {
   let s=p.selection(for:NSRange(location:0,length:p.numberOfCharacters))?.string ?? ""
   if s.isEmpty {errors.append("p\(i+1): empty full-page copy")} else {pagesCopied += 1}
  }
  for a in p.annotations where a.type == "Link" && a.bounds.minX >= 440 {
   guard let action=a.action as? PDFActionURL,action.url != nil else {continue}
   let point=CGPoint(x:a.bounds.midX,y:a.bounds.midY)
   guard let hit=p.annotation(at:point),hit.action is PDFActionURL else {errors.append("p\(i+1): failed margin URL hit");continue}
   links += 1
   let note=p.selection(for:a.bounds)?.string ?? ""
   if !note.trimmingCharacters(in:.whitespacesAndNewlines).isEmpty {selectableNotes += 1}
   let lo=max(130,a.bounds.minY-2),hi=min(775,a.bounds.maxY+2)
   if hi<=lo {continue}
   let body=CGRect(x:79,y:lo,width:358,height:hi-lo)
   if let s=p.selection(for:body),!(s.string ?? "").isEmpty {
    bodySelections += 1
    for line in s.selectionsByLine() {
     let b=line.bounds(for:p)
     if b.maxX>440 || b.minX<76 {errors.append("p\(i+1): body-region copy reaches margin x=\(b.minX)..\(b.maxX)")}
    }
   }
  }
 }
 reports.append(["file":URL(fileURLWithPath:arg).lastPathComponent,"pages":d.pageCount,"copyablePages":pagesCopied,"workingMarginLinks":links,"bodySelectionsBesideNotes":bodySelections,"selectableMarginLinkTexts":selectableNotes])
 if links==0 || bodySelections==0 {errors.append("no actual margin/link body samples")}
}
let output:[String:Any]=["mechanism":"Existing deferred selectable margin text; body-region PDFKit selections and URL hit tests","reports":reports,"errors":errors,"passed":errors.isEmpty]
let data=try! JSONSerialization.data(withJSONObject:output,options:[.prettyPrinted,.sortedKeys])
print(String(data:data,encoding:.utf8)!)
exit(errors.isEmpty ? 0:1)
