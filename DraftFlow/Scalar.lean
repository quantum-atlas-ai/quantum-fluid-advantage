module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

namespace DraftFlow
@[expose] public section
open Finset

/-- Raw modular-exponent test at every cell, including cell zero. -/
def hits {G : Type*} [Monoid G] [DecidableEq G] (a : G) (L : ℕ) : ℕ :=
  ∑ j ∈ range L, if a^j = 1 then 1 else 0

theorem hits_eq {G : Type*} [Monoid G] [DecidableEq G] (a : G) (n : ℕ) :
    hits a (n+1) = n / orderOf a + 1 := by
  unfold hits
  rw [sum_range_succ']
  simp only [pow_zero, ite_true]
  congr 1
  simp_rw [← orderOf_dvd_iff_pow_eq_one]
  simpa [sum_boole] using Nat.card_multiples n (orderOf a)

/-- Strict rounding bound even when the last period is incomplete. -/
theorem hits_accuracy {G : Type*} [Monoid G] [DecidableEq G] (a : G) (n : ℕ)
    (hr : 0 < orderOf a) :
    |(hits a (n+1) : ℝ) / (n+1) - 1 / (orderOf a : ℝ)| < 1 / (n+1) := by
  rw [hits_eq]
  set r := orderOf a with heq
  have h₁ := Nat.div_mul_le_self n r
  have h₂ : n < (n / r + 1) * r := by
    have h := Nat.mod_lt n hr
    have e := Nat.mod_add_div n r
    rw [Nat.mul_comm r] at e
    rw [Nat.add_mul, one_mul]
    omega
  have a₁ : (n / r : ℕ) * (r:ℝ) ≤ n := by exact_mod_cast h₁
  have a₂ : (n:ℝ)+1 ≤ ((n/r:ℕ)+1 : ℝ)*r := by exact_mod_cast h₂
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have hn : (0:ℝ) < n+1 := by positivity
  push_cast
  rw [abs_lt]
  constructor <;> field_simp <;> nlinarith

/-- Explicit decoder: round the reciprocal to the nearest integer. -/
noncomputable def decode (v : ℝ) : ℕ := ⌊1/v + 1/2⌋₊

/-- On our tighter error budget nearest-integer rounding is unambiguous. -/
theorem decode_close {r m : ℕ} (hr : 0 < r) (hm : r ≤ m) {v : ℝ}
    (hv : |v - 1/(r:ℝ)| < 1/(4*(m:ℝ)^2)) : decode v = r := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have rm : (r:ℝ) ≤ m := by exact_mod_cast hm
  have sq : (r:ℝ)^2 ≤ (m:ℝ)^2 := by nlinarith
  have h : |v-1/(r:ℝ)| < 1/(4*(r:ℝ)^2) :=
    hv.trans_le (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [abs_lt] at h
  have hlow : 4*r^2*v > 4*(r:ℝ)-1 := by
    have hh := h.1
    field_simp at hh
    nlinarith
  have hupp : 4*r^2*v < 4*(r:ℝ)+1 := by
    have hh := h.2
    field_simp at hh
    nlinarith
  have vp : 0 < v := by
    by_contra! neg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r:ℝ)) neg]
  have half : 1/(2*(r:ℝ)) < v := by
    rw [div_lt_iff₀ (by positivity)]
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_right hn rp.le]
  have hv2 := (div_lt_iff₀ (by positivity : 0<2*(r:ℝ))).mp half
  have inv : |1/v-(r:ℝ)| < 1/2 := by
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ vp]
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ 4*(r:ℝ) by positivity)]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ vp]
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ 4*(r:ℝ) by positivity)]
  unfold decode
  apply (Nat.floor_eq_iff (by positivity)).2
  rw [abs_lt] at inv
  constructor <;> linarith

/-- The cell-integrated transported shear for A=1/64. -/
noncomputable def volume {G : Type*} [Monoid G] [DecidableEq G] (a : G) (n : ℕ) : ℝ :=
  hits a (n+1) / (256 * ((n:ℝ)+1))

theorem volume_recovers {G : Type*} [Monoid G] [DecidableEq G] (a : G) (n m : ℕ)
    (hr : 0 < orderOf a) (hm : orderOf a ≤ m) (hL : 64*m^2 ≤ n+1) (v : ℝ)
    (err : |v-volume a n| ≤ 1/(8192*(m:ℝ)^2)) :
    decode (256*v) = orderOf a := by
  have mp : (0:ℝ) < m := by exact_mod_cast (hr.trans_le hm)
  have hl : 64*(m:ℝ)^2 ≤ n+1 := by exact_mod_cast hL
  have hcount := hits_accuracy a n hr
  have scale : 256 * volume a n = (hits a (n+1):ℝ)/(n+1) := by
    unfold volume
    field_simp
  apply decode_close hr hm
  calc
    _ ≤ |256*v - 256*volume a n| + |256*volume a n - 1/(orderOf a : ℝ)| := abs_sub_le _ _ _
    _ < 256*(1/(8192*(m:ℝ)^2)) + 1/(n+1) := by
      rw [← mul_sub, abs_mul, scale]
      exact add_lt_add_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left err (show (0:ℝ) ≤ 256 by norm_num)) hcount
    _ ≤ 256*(1/(8192*(m:ℝ)^2)) + 1/(64*(m:ℝ)^2) := by
      gcongr
    _ < _ := by field_simp; nlinarith

end
end DraftFlow
