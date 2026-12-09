import QuantumFluidAdvantage.ClebschComputableGauge.PaidBoundCompressionControl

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

def state (fields : Fin 4 → CanonicalCodec.Bits) (counter : CanonicalCodec.Bits)
    (compare : ReadonlyCompare.Slot → CanonicalCodec.Bits) (inputs : Bool → CanonicalCodec.Bits)
    (test out : CanonicalCodec.Bits) : Slot → CanonicalCodec.Bits
  | .fields (.field i) => fields i
  | .counter => counter
  | .compare k => compare k
  | .threshold (.input b) => inputs b
  | .threshold .output => test
  | .output => out
  | _ => []

theorem frame_target {K : Type} [DecidableEq K] (code : K → Slot) (hinj : Function.Injective code)
    (S T : Slot → CanonicalCodec.Bits) (data : K → CanonicalCodec.Bits)
    (hi : ∀ k,T (code k)=data k) (ho : ∀ j,(∀ k,code k≠j) → T j=S j) : StackCall.frame code S data=T := by
  classical
  funext j
  by_cases hj : ∃ k,code k=j
  · obtain ⟨k,rfl⟩ := hj
    rw [StackCall.frame_at code S data hinj,hi]
  · rw [WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

/-- Lift an actual child execution into this specific compression parent,
preserving all banks outside its injection and the untouched local fields. -/
theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v x,get (put v x)=x) (hp : ∀ v x y,put (put v x) y=put v y) (hs : ∀ v,put v (get v)=v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l,program (labels l)=StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → CanonicalCodec.Bits) (s t : K → CanonicalCodec.Bits) (l : Λ) (last : σ) (budget : ℕ)
    (e : Stacks.Execution M ⟨some l,get v,s⟩ ⟨none,last,t⟩ budget)
    (hS : ∀ k,S (code k)=s k) (hT : ∀ k,T (code k)=t k)
    (hout : ∀ j,(∀ k,code k≠j) → T j=S j) :
    Stacks.Execution program ⟨some (labels l),v,S⟩ ⟨some ret,put v last,T⟩ budget := by
  obtain ⟨ticks,hr,hc⟩ := e
  obtain ⟨hn,hnc⟩ := StackCall.execution code labels ret get put (StackCall.frame code S)
    (fun data k => StackCall.frame_at code S data hinj k)
    (fun data k bits => StackCall.frame_update code S data hinj k bits)
    hg hp M program hcode v ticks _ _ hr
  have hi := StackCall.frame_same code S s hinj hS
  have hf := frame_target code hinj S T t hT hout
  refine ⟨ticks,?_,?_⟩
  · simpa only [StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi,hf] using hn
  · simpa only [StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hnc.trans_le hc

def originalFields (q : RedundantRational.Frac) : Fin 4 → CanonicalCodec.Bits :=
  Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.operands q.num.1.bits q.num.2.bits q.den.1.bits q.den.2.bits

theorem parse_call (q : RedundantRational.Frac) :
    Stacks.Execution program (TM2.init (Slot.fields .raw) (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).reverse)
      ⟨some (.copyDen false .emit),default,state (originalFields q) [] (fun _ => []) (fun _ => []) [] []⟩
      (3000*(1+(Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).length)^2) := by
  have hinj : Function.Injective Slot.fields := fun _ _ h => Slot.fields.inj h
  have e := Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.raw_fields q
  change Stacks.Execution Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.program ⟨some default,Local.fields default,_⟩ ⟨none,default,_⟩ _ at e
  have h := lift Slot.fields hinj Label.parse (.copyDen false .emit) Local.fields putFields
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Fields.program (fun _ => rfl) default
    (TM2.init (Slot.fields .raw) (Qatlib.Concepts.EffectiveGauge.RawMachine.PaidRationalBridge.encode q).reverse : Config).stk
    (state (originalFields q) [] (fun _ => []) (fun _ => []) [] []) _ _ default default _ e
    (by intro k; cases k <;> rfl)
    (by intro k; cases k <;> rfl)
    (by
      intro k hk
      cases k with
      | fields j => exact (hk j rfl).elim
      | threshold j => cases j <;> rfl
      | _ => rfl)
  exact h

theorem copy_den_call (second : Bool) (fields : Fin 4 → CanonicalCodec.Bits) (counter : CanonicalCodec.Bits)
    (cmp : ReadonlyCompare.Slot → CanonicalCodec.Bits) (inputs : Bool → CanonicalCodec.Bits)
    (test out : CanonicalCodec.Bits) (he : cmp (if second then .second else .first)=[]) :
    Stacks.Execution program ⟨some (.copyDen second .emit),default,state fields counter cmp inputs test out⟩
      ⟨some (afterCopyDen second),default,
        state fields counter (Function.update cmp (if second then .second else .first)
          (fields (if second then 3 else 2)).reverse) inputs test out⟩
      (25*(1+(fields (if second then 3 else 2)).length)^2) := by
  let bits := fields (if second then 3 else 2)
  have hinj : Function.Injective (copyDenCode second) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [copyDenCode]
  obtain ⟨hr,hc⟩ := NatEmit.copy_complete bits [] none
  simp only [List.append_nil] at hr
  have hb := NatEmit.copy_clock_bound bits [] none
  simp only [List.length_nil,Nat.add_zero] at hb
  refine lift (copyDenCode second) hinj (Label.copyDen second) (afterCopyDen second) Local.io putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) NatEmit.program (fun _ => rfl) default
    _ _ _ _ .emit none _ ⟨2*bits.length+3,hr,hb⟩ ?_ ?_ ?_
  · intro k
    fin_cases k
    · rfl
    · rfl
    · exact he
  · intro k
    fin_cases k
    · rfl
    · rfl
    · exact Function.update_self _ _ _
  · intro k hk
    cases k with
    | compare j =>
      have hn : j≠(if second then .second else .first) := fun h => hk 2 (congrArg Slot.compare h.symm)
      exact Function.update_of_ne hn _ _
    | fields j => cases j <;> rfl
    | threshold j => cases j <;> rfl
    | _ => rfl

def comparedLocal (left right : CanonicalCodec.Bits) : Local :=
  putCompare default ((ReadonlyCompare.order left right,none,none),none)

theorem compare_call (fields : Fin 4 → CanonicalCodec.Bits) (counter left right : CanonicalCodec.Bits)
    (inputs : Bool → CanonicalCodec.Bits) (test out : CanonicalCodec.Bits) :
    Stacks.Execution program
      ⟨some (.compare default),default,state fields counter (ReadonlyCompare.store left right [] [] []) inputs test out⟩
      ⟨some .chooseOrientation,comparedLocal left right,
        state fields counter (ReadonlyCompare.store left right [] [] []) inputs test out⟩
      (100*(1+left.length+right.length)^2) := by
  have hinj : Function.Injective Slot.compare := fun _ _ h => Slot.compare.inj h
  obtain ⟨ticks,hr,hc⟩ := ReadonlyCompare.complete left right Qatlib.Concepts.EffectiveGauge.RawMachine.PaidBoundCompression.Threshold.initialCmp
  exact lift Slot.compare hinj Label.compare .chooseOrientation Local.compare putCompare
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) ReadonlyCompare.program (fun _ => rfl) default
    _ _ _ _ default _ _ ⟨ticks,hr,hc⟩
    (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl)

end PaidBoundCompression.Machine
end QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge
