module
public import DraftFlow.Laws
public import Qatlib.Concepts.PeriodSampling.OrderRecovery.PairLCMOrderRecovery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace DraftFlow.Quantum
@[expose] public section
open Finset Qatlib.Concepts.PeriodSampling.OrderRecovery DraftFlow.Spectrum

/-- The recovered fractions of the specification decoder are real continued
fraction convergents; the scan's own running time is excluded from this lemma. -/
theorem accepted_is_convergent (B M y p q : ℕ) (clock : 2*B^2<M)
    (result : (boundedRationalDecode B M y).1=some (p,q)) :
    ∃ k, (p:ℚ)/q = ((y:ℝ)/M).convergent k := by
  obtain ⟨hq,hB,_,acc⟩ := boundedRationalDecode_sound B M y p q result
  have ok : Nat.Coprime p q ∧ |(y:ℤ)*q-(p:ℤ)*M|≤q := of_decide_eq_true acc
  have cm : 0<M := by omega
  have w := (boundedRational_window_iff M y p q cm hq).2 ok.2
  have denom : ((p:ℚ)/q).den=q := by
    simpa using Rat.den_div_eq_of_coprime (a:=(p:ℤ)) (b:=(q:ℤ)) (by exact_mod_cast hq) (by simpa using ok.1)
  apply Real.exists_rat_eq_convergent
  rw [denom]
  have w' : |(y:ℝ)/M-((p:ℚ)/q:ℚ)|≤1/(M:ℝ) := by
    have wr := (Rat.cast_le (K := ℝ)).2 w
    simpa using wr
  have pos : (0:ℝ)<2*(q:ℝ)^2 := by positivity
  refine w'.trans_lt (one_div_lt_one_div_of_lt pos ?_)
  have v : 2*q^2<M := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hB 2)) clock
  exact_mod_cast v

/-- A noisy physical mixture of zero frequency and the actual modular circuit
Born law still gives a verified order with constant probability per pair. -/
theorem mixed_pair (N M : ℕ) [NeZero N] (a : (ZMod N)ˣ) (hM : 0<M)
    (hN : 1<N) (r : 1<orderOf a) (clock : 2*N^2<M) (β : ℝ) (bl : 0≤β) (bu : β≤0.45)
    (obs : Fin M → ℝ) (op : ∀ i, 0≤obs i) (onorm : ∑ i, obs i=1) :
    let P := (modularOrderLaw N M a hM).prob
    let mix := fun i : Fin M => (if i.val=0 then β else 0)+(1-β)*P i
    tv obs mix≤0.005 →
    0.038 ≤ ∑ ij ∈ univ.filter (fun ij : Fin M × Fin M => (pairLCMOrderDecode N M a ij).1=some (orderOf a)),
      obs ij.1*obs ij.2 := by
  intro P mix close
  let G := univ.filter (fun ij : Fin M × Fin M => (pairLCMOrderDecode N M a ij).1=some (orderOf a))
  have bb : 0≤1-β := by linarith
  have pp := (modularOrderLaw N M a hM).nonneg
  have pn := (modularOrderLaw N M a hM).sum_one
  have ml (i : Fin M) : (1-β)*P i ≤ mix i := by
    dsimp [mix]; split <;> linarith
  have mp (i : Fin M) : 0≤mix i := (mul_nonneg bb (pp i)).trans (ml i)
  have mnorm : ∑ i, mix i=1 := by
    have dirac (i : Fin M) : (i.val=0) ↔ i=⟨0,hM⟩ := by constructor <;> intro h; exact Fin.ext h; rw [h]
    simp [mix,dirac,sum_add_distrib,← mul_sum,P,pn]
  have prodnorm (v : Fin M → ℝ) (hv : ∑ i, v i=1) :
      (∑ ij : Fin M × Fin M, v ij.1*v ij.2)=1 := by simp [Fintype.sum_prod_type,← mul_sum,hv]
  have dev := event_le_tv (fun ij : Fin M × Fin M => obs ij.1*obs ij.2) (fun ij => mix ij.1*mix ij.2)
    ((prodnorm _ onorm).trans (prodnorm _ mnorm).symm) G
  have noise := pair_tv obs mix op mp onorm mnorm
  have ideal := pair_lcm_order_actual_fresh_success_bound N M a hM hN r clock
  change (8/Real.pi^2)^2/4 ≤ ∑ ij ∈ G, P ij.1*P ij.2 at ideal
  have hπ := Real.pi_lt_d4
  have pp0 := Real.pi_pos
  have p2 : Real.pi^2<10 := by nlinarith [mul_nonneg (sub_nonneg.mpr hπ.le) (show 0≤3.1416+Real.pi by positivity)]
  have c : (0.8:ℝ)≤8/Real.pi^2 := (le_div_iff₀ (by positivity)).2 (by linarith)
  have prob : (0.16:ℝ)≤ ∑ ij ∈ G, P ij.1*P ij.2 := by nlinarith [sq_nonneg (8/Real.pi^2-0.8)]
  have point (ij : Fin M × Fin M) :
      (1-β)^2*(P ij.1*P ij.2) ≤ mix ij.1*mix ij.2 := by
    convert mul_le_mul (ml ij.1) (ml ij.2) (mul_nonneg bb (pp ij.2)) (mp ij.1) using 1; ring
  have mass := sum_le_sum (s:=G) (fun ij _ => point ij)
  rw [← mul_sum] at mass
  have bp : (0.55:ℝ)^2≤(1-β)^2 := by nlinarith [sq_nonneg (0.45-β)]
  have good := (mul_le_mul bp prob (by norm_num) (sq_nonneg _)).trans mass
  change _ ≤ ∑ ij ∈ G, obs ij.1*obs ij.2
  have aa := abs_le.mp dev
  linarith

theorem independent_pair_budget : (2/3:ℝ)<1-(1-0.038)^32 := by norm_num

end
end DraftFlow.Quantum
