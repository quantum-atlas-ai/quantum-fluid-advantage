import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundFieldExecution
import Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundThresholdBudget

open Qatlib.Concepts.EffectiveGauge.CodedFloor
open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open Qatlib.Concepts.EffectiveGauge.RationalFlow
open Qatlib.Concepts.EffectiveGauge.RawMachine
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge
open Qatlib.Concepts.BitWordCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine
open CanonicalCodec.TM
namespace PaidBoundCompression.Machine

inductive Slot where
  | fields (k : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.Slot)
  | threshold (k : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.Slot)
  | compare (k : ReadonlyCompare.Slot)
  | addition (k : CanonicalNatAddition.Slot)
  | counterRead (k : NatReadEmit.Slot)
  | counter | counterEncoded | temporary | output
  deriving DecidableEq,Fintype

structure Local where
  fields : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.Local := default
  threshold : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.Local := default
  compare : ReadonlyCompare.Local := Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.initialCmp
  addition : CanonicalNatAddition.Local := default
  counterRead : NatReadEmit.Local := default
  io : Option Bool := none
instance : Inhabited Local := ⟨{}⟩

private def localEquiv : Local ≃
    Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.Local × Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.Local × ReadonlyCompare.Local × CanonicalNatAddition.Local × NatReadEmit.Local × Option Bool where
  toFun v := (v.fields,v.threshold,v.compare,v.addition,v.counterRead,v.io)
  invFun v := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2⟩
  left_inv v := by cases v; rfl
  right_inv v := by rcases v with ⟨a,b,c,d,e,f⟩; rfl
instance : Fintype Local := Fintype.ofEquiv _ localEquiv.symm

inductive Label where
  | parse (l : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.Label)
  | copyDen (second : Bool) (l : NatEmit.Label)
  | compare (l : ReadonlyCompare.Label)
  | chooseOrientation
  | drainCompare (swap second : Bool) (l : Fin 1)
  | beginSide (right swap : Bool)
  | emit (right swap : Bool) (i : Fin 3) (l : NatEmit.Label)
  | threshold (swap : Bool) (l : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.Label)
  | chooseThreshold (swap : Bool)
  | emitIncrement (swap : Bool) (l : NatEmit.Label)
  | addOne (swap : Bool)
  | add (swap : Bool) (l : CanonicalNatAddition.Label)
  | clearOldCounter (swap : Bool) (l : Fin 1)
  | transferNewCounter (swap : Bool) (l : Fin 1)
  | readNewCounter (swap : Bool) (l : NatReadEmit.Label)
  | clearCounterEncoding (swap : Bool) (l : Fin 1)
  | resetCounter (swap : Bool)
  | finish (l : NatEmit.Label)
  | clearField (i : Fin 4) (l : Fin 1)
  | clearCounter (l : Fin 1)
  | done
  deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.parse default⟩
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def putFields (v : Local) (w : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.Local) : Local := {v with fields:=w}
def putThreshold (v : Local) (w : Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.Local) : Local := {v with threshold:=w}
def putCompare (v : Local) (w : ReadonlyCompare.Local) : Local := {v with compare:=w}
def putAddition (v : Local) (w : CanonicalNatAddition.Local) : Local := {v with addition:=w}
def putCounterRead (v : Local) (w : NatReadEmit.Local) : Local := {v with counterRead:=w}
def putIO (v : Local) (w : Option Bool) : Local := {v with io:=w}

def copyDenCode (second : Bool) : Fin 3 → Slot
  | 0 => .fields (.field (if second then 3 else 2))
  | 1 => .temporary
  | _ => .compare (if second then .second else .first)
def afterCopyDen (second : Bool) : Label :=
  if second then .compare default else .copyDen true .emit

def operandSlot (right swap : Bool) (i : Fin 3) : Slot :=
  if i=1 then .counter else if i=0 then
    .fields (.field (if xor right swap then 1 else 0)) else
    .fields (.field (if xor right swap then 2 else 3))
def emitCode (right swap : Bool) (i : Fin 3) : Fin 3 → Slot
  | 0 => operandSlot right swap i
  | 1 => .temporary
  | _ => .threshold (.input right)
def afterEmit (right swap : Bool) (i : Fin 3) : Label :=
  if h : i.val+1<3 then .emit right swap ⟨i.val+1,h⟩ .count else
    if right then .threshold swap default else .beginSide true swap

def incrementEmitCode : Fin 3 → Slot
  | 0 => .counter
  | 1 => .temporary
  | _ => .addition .raw
def newCounterTransferCode : Fin 2 → Slot
  | 0 => .addition .output
  | _ => .counterRead .reader
def newCounterReadCode : NatReadEmit.Slot → Slot
  | .value => .counter
  | .output => .counterEncoded
  | k => .counterRead k
def finishCode : Fin 3 → Slot
  | 0 => .counter
  | 1 => .temporary
  | _ => .output
def afterClearField (i : Fin 4) : Label :=
  if h : i.val+1<4 then .clearField ⟨i.val+1,h⟩ 0 else .clearCounter 0

/-- One fixed native finite-control program. Neither the answer q, its
orientation, a semantic ceil witness nor a search fuel is stored in Local.
The counter is a physical binary stack, initially empty for Nat.bits 0. -/
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .parse l => StackCall.stmt Slot.fields Label.parse (.copyDen false .emit)
      Local.fields putFields (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.program l)
  | .copyDen second l => StackCall.stmt (copyDenCode second) (Label.copyDen second) (afterCopyDen second)
      Local.io putIO (NatEmit.program l)
  | .compare l => StackCall.stmt Slot.compare Label.compare .chooseOrientation
      Local.compare putCompare (ReadonlyCompare.program l)
  | .chooseOrientation => .branch (fun v => decide (v.compare.1.1=BinaryCompare.Tag.lt))
      (.load (fun _ => default) (.goto (fun _ => .drainCompare true false 0)))
      (.load (fun _ => default) (.goto (fun _ => .drainCompare false false 0)))
  | .drainCompare swap second l => StackCall.stmt
      (fun _ : Fin 1 => .compare (if second then .second else .first))
      (Label.drainCompare swap second) (if second then .beginSide false swap else .drainCompare swap true 0)
      Local.io putIO (Normalization.drainProgram l)
  | .beginSide right swap => Stacks.pushBits (.threshold (.input right)) (CanonicalCodec.natBits 256)
      (.goto (fun _ => .emit right swap 0 .count))
  | .emit right swap i l => StackCall.stmt (emitCode right swap i) (Label.emit right swap i) (afterEmit right swap i)
      Local.io putIO (NatEmit.program l)
  | .threshold swap l => StackCall.stmt Slot.threshold (Label.threshold swap) (.chooseThreshold swap)
      Local.threshold putThreshold (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.program l)
  | .chooseThreshold swap => .pop (.threshold .output) putIO
      (.branch (fun v => v.io==some true)
        (.load (fun _ => default) (.goto (fun _ => .finish .count)))
        (.load (fun _ => default) (.goto (fun _ => .emitIncrement swap .count))))
  | .emitIncrement swap l => StackCall.stmt incrementEmitCode (Label.emitIncrement swap) (.addOne swap)
      Local.io putIO (NatEmit.program l)
  | .addOne swap => Stacks.pushBits (.addition .raw) (CanonicalCodec.natBits 1)
      (.goto (fun _ => .add swap default))
  | .add swap l => StackCall.stmt Slot.addition (Label.add swap) (.clearOldCounter swap 0)
      Local.addition putAddition (CanonicalNatAddition.program l)
  | .clearOldCounter swap l => StackCall.stmt (fun _ : Fin 1 => Slot.counter)
      (Label.clearOldCounter swap) (.transferNewCounter swap 0) Local.io putIO (Normalization.drainProgram l)
  | .transferNewCounter swap l => StackCall.stmt newCounterTransferCode (Label.transferNewCounter swap)
      (.readNewCounter swap default) Local.io putIO (Stacks.transferProgram l)
  | .readNewCounter swap l => StackCall.stmt newCounterReadCode (Label.readNewCounter swap)
      (.clearCounterEncoding swap 0) Local.counterRead putCounterRead (NatReadEmit.program l)
  | .clearCounterEncoding swap l => StackCall.stmt (fun _ : Fin 1 => Slot.counterEncoded)
      (Label.clearCounterEncoding swap) (.resetCounter swap) Local.io putIO (Normalization.drainProgram l)
  | .resetCounter swap => .load (fun _ => default) (.goto (fun _ => .beginSide false swap))
  | .finish l => StackCall.stmt finishCode Label.finish (.clearField 0 0) Local.io putIO (NatEmit.program l)
  | .clearField i l => StackCall.stmt (fun _ : Fin 1 => .fields (.field i))
      (Label.clearField i) (afterClearField i) Local.io putIO (Normalization.drainProgram l)
  | .clearCounter l => StackCall.stmt (fun _ : Fin 1 => Slot.counter)
      Label.clearCounter .done Local.io putIO (Normalization.drainProgram l)
  | .done => .load (fun _ => default) .halt

end PaidBoundCompression.Machine
end QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge
