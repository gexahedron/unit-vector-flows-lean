module

public import JainFirst.Floer.RoundTrineDiscOffShellLayerAudit
public import JainFirst.Floer.RoundTrineDiscMarkedReturnAudit
public import JainFirst.Floer.RoundTrineDiscEndpointAcceptance

/-! Guarded audit of the actual standalone native round trine endpoint package. -/

/-- info: 'JainFirst.NativeInterface.V2.roundTrineDiscEndpointAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineDiscEndpointAcceptance
