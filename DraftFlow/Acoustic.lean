module
public import DraftFlow.Scalar
namespace DraftFlow
@[expose] public section
open Finset

noncomputable def pressure (D x y : ℝ) := (D+y-x)^3/24

noncomputable def oddPressure (D x y : ℝ) :=
  (pressure D x y - pressure D (-x) y - pressure D x (-y) + pressure D (-x) (-y))/4

theorem four_pressures (D x y : ℝ) : oddPressure D x y = -D*x*y/4 := by
  unfold oddPressure pressure
  ring

/-- Any four characteristic values, including values taken at displaced feet. -/
theorem centered_pressure (up um vp vm : ℝ) :
    ((vp-up)^3 - (vp-um)^3 - (vm-up)^3 + (vm-um)^3)/96 =
      -((vp+vm-up-um)/2)*((up-um)/2)*((vp-vm)/2)/4 := by ring

def polarity (v : Bool) : ℝ := if v then 1 else -1

noncomputable def mixed {G : Type*} [Monoid G] [DecidableEq G] (a : G)
    (n : ℕ) (h : ℝ) (f : ℕ → Bool) : ℝ :=
  (∑ j ∈ range (n+1), oddPressure 2 (h*polarity (f j))
    (if a^j = 1 then h*polarity (f j) else -(h*polarity (f j)))) / (n+1)

theorem mixed_exact {G : Type*} [Monoid G] [DecidableEq G] (a : G)
    (n : ℕ) (h : ℝ) (f : ℕ → Bool) :
    mixed a n h f = (-h^2/2)*(512*volume a n - 1) := by
  have entry (j : ℕ) :
      oddPressure 2 (h*polarity (f j))
        (if a^j=1 then h*polarity (f j) else -(h*polarity (f j))) =
      (-h^2/2)*(2*((if a^j=1 then 1 else 0 : ℕ):ℝ)-1) := by
    by_cases ha : a^j=1 <;> cases f j <;> simp [four_pressures, ha, polarity] <;> ring
  unfold mixed volume hits
  simp_rw [entry]
  rw [← mul_sum, sum_sub_distrib, ← mul_sum]
  push_cast
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  have hp : (0:ℝ) < n+1 := by positivity
  field_simp
  ring

theorem mixed_recovers {G : Type*} [Monoid G] [DecidableEq G] (a : G)
    (n m : ℕ) (h v : ℝ) (f : ℕ → Bool) (hh : 0<h)
    (hr : 0 < orderOf a) (hm : orderOf a ≤ m) (hL : 64*m^2 ≤ n+1)
    (err : |v-mixed a n h f| ≤ (h^2/2)/(16*(m:ℝ)^2)) :
    decode ((1+v/(-h^2/2))/2) = orderOf a := by
  have mp : (0:ℝ) < m := by exact_mod_cast (hr.trans_le hm)
  let C := -h^2/2
  have hc : C<0 := by dsimp [C]; nlinarith [sq_pos_of_pos hh]
  have he : mixed a n h f = C*(512*volume a n-1) := mixed_exact .. 
  have eqn : (1+v/C)/512-volume a n = (v-mixed a n h f)/(512*C) := by
    rw [he]; field_simp [ne_of_lt hc]; ring
  have e : |(1+v/C)/512-volume a n| ≤ 1/(8192*(m:ℝ)^2) := by
    rw [eqn, abs_div, abs_mul, abs_of_neg hc]
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 512)]
    have hn : 0 < -C := neg_pos.mpr hc
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<512) hn)).2
    refine err.trans (le_of_eq ?_)
    dsimp [C]; field_simp; ring
  convert volume_recovers a n m hr hm hL _ e using 2; dsimp [C]; ring

end
end DraftFlow
