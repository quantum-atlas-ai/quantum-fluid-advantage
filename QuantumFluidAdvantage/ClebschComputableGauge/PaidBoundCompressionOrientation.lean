import QuantumFluidAdvantage.ClebschComputableGauge.PaidBoundCompressionCalls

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

def denSwap (q : RedundantRational.Frac) : Bool := decide (q.den.1<q.den.2)

theorem denominator_order (q : RedundantRational.Frac) :
    decide (ReadonlyCompare.order q.den.1.bits.reverse q.den.2.bits.reverse=BinaryCompare.Tag.lt)=denSwap q := by
  simp only [ReadonlyCompare.order,List.reverse_reverse,CanonicalCodec.binaryValue_bits,denSwap]
  split_ifs <;> simp_all

/-- The orientation mode is obtained from the actual comparison register
before that register is reset. It is not an input flag. -/
theorem choose_orientation_call (fields : Fin 4 → CanonicalCodec.Bits) (counter left right : CanonicalCodec.Bits)
    (inputs : Bool → CanonicalCodec.Bits) (test out : CanonicalCodec.Bits) :
    Stacks.Execution program
      ⟨some .chooseOrientation,comparedLocal left right,
        state fields counter (ReadonlyCompare.store left right [] [] []) inputs test out⟩
      ⟨some (.drainCompare (decide (ReadonlyCompare.order left right=BinaryCompare.Tag.lt)) false 0),default,
        state fields counter (ReadonlyCompare.store left right [] [] []) inputs test out⟩ 1 := by
  have hs : TM2.step program
      ⟨some .chooseOrientation,comparedLocal left right,
        state fields counter (ReadonlyCompare.store left right [] [] []) inputs test out⟩=
      some ⟨some (.drainCompare (decide (ReadonlyCompare.order left right=BinaryCompare.Tag.lt)) false 0),default,
        state fields counter (ReadonlyCompare.store left right [] [] []) inputs test out⟩ := by
    cases h : ReadonlyCompare.order left right <;>
      simp [TM2.step,program,TM2.stepAux,comparedLocal,putCompare,h]
  refine ⟨1,by rw [Stacks.run_one]; exact hs,?_⟩
  rw [Stacks.stackRunClock,hs]
  cases h : ReadonlyCompare.order left right <;>
    simp [program,Stacks.stackClock,Stacks.stackRunClock,comparedLocal,putCompare,h]

theorem drain_compare_call (swap second : Bool) (fields : Fin 4 → CanonicalCodec.Bits) (counter : CanonicalCodec.Bits)
    (cmp : ReadonlyCompare.Slot → CanonicalCodec.Bits) (inputs : Bool → CanonicalCodec.Bits) (test out : CanonicalCodec.Bits) :
    Stacks.Execution program
      ⟨some (.drainCompare swap second 0),default,state fields counter cmp inputs test out⟩
      ⟨some (if second then .beginSide false swap else .drainCompare swap true 0),default,
        state fields counter (Function.update cmp (if second then .second else .first) []) inputs test out⟩
      ((cmp (if second then .second else .first)).length^2+3*(cmp (if second then .second else .first)).length+3) := by
  let dest : ReadonlyCompare.Slot := if second then .second else .first
  have hr := Normalization.drain_run (cmp dest) none
  have hc := Normalization.drain_clock (cmp dest) none
  refine lift (fun _ : Fin 1 => Slot.compare dest) (fun _ _ _ => Subsingleton.elim _ _)
    (Label.drainCompare swap second) (if second then .beginSide false swap else .drainCompare swap true 0)
    Local.io putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Normalization.drainProgram (fun _ => rfl)
    default _ _ _ _ 0 none _ ⟨(cmp dest).length+1,hr,hc.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; exact Function.update_self _ _ _
  · intro k hk
    cases k with
    | compare j =>
      have hn : j≠dest := fun h => hk 0 (congrArg Slot.compare h.symm)
      exact Function.update_of_ne hn _ _
    | fields j => cases j <;> rfl
    | threshold j => cases j <;> rfl
    | _ => rfl

end PaidBoundCompression.Machine
end QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge
