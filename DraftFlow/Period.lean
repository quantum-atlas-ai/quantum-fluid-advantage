module
public import DraftFlow.Laws
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
namespace DraftFlow.Spectrum
@[expose] public section
open Finset

/-- Exact character expansion used when passing from equal residue labels to a
mixture of phase estimation peaks. -/
theorem frequency_selector {G : Type*} [Group G] [DecidableEq G] (a : G)
    [NeZero (orderOf a)] (j k : ℕ) :
    (∑ h : ZMod (orderOf a), ZMod.stdAddChar (((j:ZMod (orderOf a))-(k:ZMod (orderOf a)))*h)) =
      if a^j=a^k then (orderOf a:ℂ) else 0 := by
  have eqv : a^j=a^k ↔ (j : ZMod (orderOf a))=k :=
    pow_eq_pow_iff_modEq.trans (ZMod.natCast_eq_natCast_iff ..).symm
  by_cases he : a^j=a^k
  · simp [he,eqv.mp he,ZMod.card]
  · rw [ite_eq_right he]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ (sub_ne_zero.mpr (he ∘ eqv.mpr)))

/-- Exact closed form for all complete mask rows with the physical cyclic seam. -/
theorem cyclic_detector {G : Type*} [Group G] [DecidableEq G] (a : G)
    (n : ℕ) (code : G → Word n) (hinj : Function.Injective code)
    (Q d : ℕ) (hd : d≤Q) :
    let r := orderOf a
    (∑ x ∈ range Q, average n (fun y => character n y (code (a^x)) *
      character n y (code (a^(if x+d<Q then x+d else x+d-Q))))) =
      (Q-d:ℕ)*(if r ∣ d then (1:ℝ) else 0) +
          (d:ℝ)*(if r ∣ Q-d then (1:ℝ) else 0) := by
  dsimp only
  have eqn (x : ℕ) (hx : x<Q) :
      average n (fun y => character n y (code (a^x)) *
        character n y (code (a^(if x+d<Q then x+d else x+d-Q)))) =
      if x < Q-d then (if orderOf a ∣ d then (1:ℝ) else 0)
      else (if orderOf a ∣ Q-d then 1 else 0) := by
    rw [mask_orthogonality]
    simp only [hinj.eq_iff]
    by_cases h : x+d < Q
    · simp only [ite_eq_left h,ite_eq_left (show x<Q-d by omega)]
      have hh : a^x=a^(x+d) ↔ orderOf a ∣ d := by
        rw [pow_add, orderOf_dvd_iff_pow_eq_one]
        constructor
        · exact fun eq => (mul_left_cancel (show a^x*1=a^x*a^d by simpa using eq)).symm
        · intro eq; simp [eq]
      simp only [hh]
    · simp only [ite_eq_right h,ite_eq_right (show ¬x<Q-d by omega)]
      have hh : a^x=a^(x+d-Q) ↔ orderOf a ∣ (Q-d) := by
        have e : x=(x+d-Q)+(Q-d) := by omega
        conv_lhs => lhs; rw [e,pow_add]
        rw [orderOf_dvd_iff_pow_eq_one]
        constructor
        · exact fun eq => mul_left_cancel (show a^(x+d-Q)*a^(Q-d)=a^(x+d-Q)*1 by simpa using eq)
        · intro eq; simp [eq]
      simp only [hh]
  rw [sum_congr rfl (fun x hx => eqn x (mem_range.mp hx))]
  have split (v w : ℝ) : (∑ x ∈ range Q, if x<Q-d then v else w)=(Q-d:ℕ)*v+d*w := by
    conv_lhs => rw [show Q = (Q-d)+d by omega, sum_range_add]
    simp only [show (Q-d+d)-d=Q-d by omega]
    rw [sum_congr rfl (fun x hx => ite_eq_left (mem_range.mp hx))]
    have rest : ∀ x : ℕ, ¬Q-d+x<Q-d := by omega
    simp [rest]
  exact split _ _

/-- A fixed absolute correlation margin suffices after both seam and collision
errors. Gives a truth table for every candidate lag, not only the true one. -/
theorem delayed_threshold (r Q d : ℕ) (hQ : 0<Q) (hd : 12*d≤Q) (v : ℝ)
    (seam : |v- (if r ∣ d then 1-(d:ℝ)/Q else 0)| ≤ (d:ℝ)/Q+1/50)
    (observed : ℝ) (noise : |observed-v|≤1/10) :
    (1/2 < observed ↔ r ∣ d) := by
  have qp : (0:ℝ)<Q := by exact_mod_cast hQ
  have ratio : (d:ℝ)/Q ≤ 1/12 := by
    rw [div_le_iff₀ qp]; have hh : 12*(d:ℝ)≤Q := by exact_mod_cast hd
    linarith
  rw [abs_le] at noise seam
  by_cases h : r∣d
  · simp [h] at seam ⊢; linarith
  · simp [h] at seam ⊢; linarith

end
end DraftFlow.Spectrum
