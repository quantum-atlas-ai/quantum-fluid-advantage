module
public import DraftFlow.Stream
namespace DraftFlow.Stream
@[expose] public section
open QuantumFluidAdvantage.DelayedLatticeMemory Finset
/-- Weak positive collisions perturb the spatial mean of the counterpropagating
arms, at any relative offset, by at most 4tq. -/
theorem cross_mean {N : ℕ} [NeZero N] (a b : ZMod N → Bool) {q : ℝ}
    (hq : 0≤q) (h1 : q≤1) (t : ℕ) (k : ZMod N) :
    |(∑ x : ZMod N, ((evolve q (initial a b) t x).1*(evolve q (initial a b) t (x+k)).2-
      (ballistic a b t x).1*(ballistic a b t (x+k)).2))/(N:ℝ)| ≤ 4*t*q := by
  have point (x : ZMod N) : |(evolve q (initial a b) t x).1*(evolve q (initial a b) t (x+k)).2-
      (ballistic a b t x).1*(ballistic a b t (x+k)).2| ≤ 4*t*q := by
    have hb : |(ballistic a b t (x+k)).2|≤1 := by simp [ballistic,sign]; split <;> norm_num
    have e := cross_error (evolve_bounded a b hq h1 t x).1 hb
      (characteristic_error a b hq h1 t x).1 (characteristic_error a b hq h1 t (x+k)).2
    linarith
  have pos : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun x _ => point x)).trans ?_)
  simp [ZMod.card,mul_comm]
end
end DraftFlow.Stream
