module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!

# Periodic D1Q2 and the delayed parity measurement

Amplitudes here are the deviations of the two positive populations from one,
in units of the initial contrast. The common Born denominator is `4*N`.
The missing mass is an actual output. Total variation is tested on all events.
-/

namespace QuantumFluidAdvantage.DelayedLatticeMemory

@[expose] public section
open Finset
variable {N : ℕ} [NeZero N]

/-- A pair of real population deviations at every site. -/
abbrev Field (N : ℕ) := ZMod N → ℝ × ℝ

/-- Encode one classical bit as a phase sign. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- Recover the physical positive population word for either sign. -/
noncomputable def population (b : Bool) : ℝ := 1 + sign b / 8

/-- The encoding uses exactly the two positive rational values allowed at input. -/
theorem population_values (b : Bool) : population b = 7/8 ∨ population b = 9/8 := by
  cases b <;> norm_num [population, sign]

/-- Each channel of the input has absolute deviation one. -/
def initial (a b : ZMod N → Bool) : Field N := fun x => (sign (a x), sign (b x))

/-- One collision, with channel-switch probability q = ω/2, followed by opposite shifts. -/
def step (q : ℝ) (z : Field N) : Field N := fun x =>
  ((1-q)*(z (x-1)).1 + q*(z (x-1)).2,
   (1-q)*(z (x+1)).2 + q*(z (x+1)).1)

/-- The physical recurrence, starting at the given sign field. -/
def evolve (q : ℝ) (z : Field N) : ℕ → Field N
  | 0 => z
  | t+1 => step q (evolve q z t)

/-- Add the known equilibrium background and restore the physical contrast. -/
noncomputable def restore (z : Field N) : Field N := fun x =>
  (1+(z x).1/8, 1+(z x).2/8)

omit [NeZero N] in
/-- Affine equivariance of the BGK step connects the positive populations to the deviation model
at every time, including across the periodic seam. -/
theorem positive_evolution (a b : ZMod N → Bool) (q : ℝ) (t : ℕ) :
    evolve q (fun x => (population (a x), population (b x))) t =
      restore (evolve q (initial a b) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [evolve,ih]
    funext x; apply Prod.ext <;> dsimp [step,restore] <;> ring

/-- The no-switch characteristic ends at a single translated address on each arm. -/
def ballistic (a b : ZMod N → Bool) (t : ℕ) : Field N := fun x =>
  (sign (a (x-t)), sign (b (x+t)))

/-- The mean or difference is selected by the relative phase of the two arriving signs. -/
def parity (a b : ZMod N → Bool) (t : ℕ) (x : ZMod N) : Bool :=
  xor (a (x-t)) (b (x+t))

/-- False denotes density, true denotes current, and none denotes lost squared norm. -/
abbrev Output (N : ℕ) := Option (ZMod N × Bool)

/-- Squared Born numerator on a site, before division by four times the lattice size. -/
def weight (z : Field N) (x : ZMod N) (c : Bool) : ℝ :=
  if c then ((z x).1 - (z x).2)^2 else ((z x).1 + (z x).2)^2

/-- Physical point masses, including dissipation. -/
noncomputable def law (z : Field N) : Output N → ℝ
  | some (x,c) => weight z x c / (4*N)
  | none => 1 - ∑ p : ZMod N × Bool, weight z p.1 p.2 / (4*N)

/-- The coherent shift and direction Hadamard have a uniform site and a deterministic label. -/
noncomputable def ideal (a b : ZMod N → Bool) (t : ℕ) : Output N → ℝ
  | some (x,c) => if c = parity a b t x then 1/(N:ℝ) else 0
  | none => 0

/-- For finite probability laws, all event errors at most ε is the total variation criterion. -/
def WithinTV {ι : Type*} (p r : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ E : Finset ι, |∑ i ∈ E, p i - ∑ i ∈ E, r i| ≤ ε

private theorem abs_mix {p u v : ℝ} (h : 0 ≤ p) (hp : p ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |(1-p)*u + p*v| ≤ 1 := by
  calc
    _ ≤ |(1-p)*u| + |p*v| := abs_add_le _ _
    _ ≤ (1-p)*1 + p*1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp), abs_of_nonneg h]
      exact add_le_add (mul_le_mul_of_nonneg_left hu (by linarith))
        (mul_le_mul_of_nonneg_left hv h)
    _ = _ := by ring

omit [NeZero N] in
/-- The maximum principle holds for both channels at every time and input. -/
theorem evolve_bounded (a b : ZMod N → Bool) {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1)
    (t : ℕ) (x : ZMod N) :
    |(evolve q (initial a b) t x).1| ≤ 1 ∧ |(evolve q (initial a b) t x).2| ≤ 1 := by
  induction t generalizing x with
  | zero => simp [evolve, initial, sign]; constructor <;> split <;> norm_num
  | succ t ih =>
    exact ⟨abs_mix hq h1 (ih (x-1)).1 (ih (x-1)).2,
           abs_mix hq h1 (ih (x+1)).2 (ih (x+1)).1⟩

private theorem mix_error {q u v w e : ℝ} (hq : 0 ≤ q) (hu : |u| ≤ 1)
    (hv : |v| ≤ 1) (he : |u-w| ≤ e) : |(1-q)*u+q*v-w| ≤ e+2*q := by
  rw [show (1-q)*u+q*v-w = (u-w)+q*(v-u) by ring]
  refine (abs_add_le _ _).trans (add_le_add he ?_)
  rw [abs_mul, abs_of_nonneg hq, mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) hq

omit [NeZero N] in
/-- Coordinatewise coupling of the true BGK walk and its two ballistic characteristics. -/
theorem characteristic_error (a b : ZMod N → Bool) {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1)
    (t : ℕ) (x : ZMod N) :
    |(evolve q (initial a b) t x).1 - (ballistic a b t x).1| ≤ 2*t*q ∧
    |(evolve q (initial a b) t x).2 - (ballistic a b t x).2| ≤ 2*t*q := by
  induction t generalizing x with
  | zero => simp [evolve, initial, ballistic]
  | succ t ih =>
    obtain ⟨hm,hm'⟩ := evolve_bounded a b hq h1 t (x-1)
    obtain ⟨hp,hp'⟩ := evolve_bounded a b hq h1 t (x+1)
    have A := mix_error hq hm hm' (ih (x-1)).1
    have B := mix_error hq hp' hp (ih (x+1)).2
    simpa [evolve, step, ballistic, Nat.cast_succ, sub_sub, add_assoc, add_comm (1 : ZMod N),
      add_mul, mul_add] using And.intro A B

private theorem local_weight {u v e : ℝ} {a b : Bool} (hu : |u-sign a| ≤ e)
    (hv : |v-sign b| ≤ e) :
    4*(1-2*e) ≤ (if xor a b then (u-v)^2 else (u+v)^2) := by
  rw [abs_le] at hu hv
  cases a <;> cases b <;> norm_num [sign] at * <;>
    nlinarith [sq_nonneg (u+v-2), sq_nonneg (u+v+2), sq_nonneg (u-v-2), sq_nonneg (u-v+2)]

omit [NeZero N] in
/-- Each correct site-label outcome retains at least this fraction of its ballistic mass. -/
theorem correct_weight (a b : ZMod N → Bool) {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1)
    (t : ℕ) (x : ZMod N) :
    4*(1-4*t*q) ≤ weight (evolve q (initial a b) t) x (parity a b t x) := by
  obtain ⟨ha,hb⟩ := characteristic_error a b hq h1 t x
  have h := local_weight ha hb
  convert h using 1 <;> first | rfl | ring

omit [NeZero N] in
/-- The two physical channels have total site numerator at most four. -/
private theorem site_cap {z : Field N} {x : ZMod N}
    (h : |(z x).1| ≤ 1 ∧ |(z x).2| ≤ 1) : weight z x false + weight z x true ≤ 4 := by
  have hsq (u : ℝ) (hu : |u| ≤ 1) : u^2 ≤ 1 := by
    rw [abs_le] at hu
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-u) (by linarith : 0 ≤ 1+u)]
  simp only [weight, Bool.false_eq_true, ↓reduceIte]
  nlinarith [hsq _ h.1, hsq _ h.2]

/-- The physical law has unit mass including its failure symbol. -/
theorem law_sum (z : Field N) : ∑ o, law z o = 1 := by
  rw [Fintype.sum_option]
  simp [law]

/-- Starting from the promised populations, every outcome including dissipation is nonnegative. -/
theorem law_nonneg (a b : ZMod N → Bool) {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1)
    (t : ℕ) (o : Output N) : 0 ≤ law (evolve q (initial a b) t) o := by
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  cases o with
  | some p => cases p with | mk x c => cases c <;> simp [law,weight] <;> positivity
  | none =>
    simp only [law, sub_nonneg]
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _x : ZMod N, (1:ℝ)/N := by
        apply sum_le_sum; intro x _
        rw [Fintype.sum_bool, ← add_div]
        have H := site_cap (evolve_bounded a b hq h1 t x)
        rw [le_div_iff₀ hN]
        field_simp
        linarith
      _ = 1 := by simp [ZMod.card, ne_of_gt hN]

/-- Born's rule for the two ballistic phases, including the null outcome. -/
theorem ballistic_law (a b : ZMod N → Bool) (t : ℕ) :
    law (ballistic a b t) = ideal a b t := by
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs (x : ZMod N) (c : Bool) :
      weight (ballistic a b t) x c / (4*N) =
        if c = parity a b t x then 1/(N:ℝ) else 0 := by
    unfold weight ballistic parity sign
    cases a (x-t) <;> cases b (x+t) <;> cases c <;> norm_num <;> field_simp
  funext o
  cases o with
  | some p => exact hs p.1 p.2
  | none =>
    simp only [law, ideal, Fintype.sum_prod_type, hs, Fintype.sum_bool]
    have h (c : Bool) : (if true = c then 1/(N:ℝ) else 0) +
        (if false = c then 1/(N:ℝ) else 0) = 1/(N:ℝ) := by cases c <;> simp
    simp_rw [h]
    simp [ZMod.card, ne_of_gt hN]

/-- A common pointwise fraction of a probability law bounds error on every event. -/
private theorem tv_of_minorant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r : ι → ℝ} {d : ℝ} (hr : ∀ i, 0 ≤ r i) (hp₁ : ∑ i, p i = 1)
    (hr₁ : ∑ i, r i = 1) (hd : 0 ≤ d) (h : ∀ i, (1-d)*r i ≤ p i) :
    WithinTV p r d := by
  have half (E : Finset ι) : ∑ i ∈ E, r i - ∑ i ∈ E, p i ≤ d := by
    have hE : ∑ i ∈ E, r i ≤ 1 := hr₁ ▸ sum_le_univ_sum_of_nonneg hr
    have hmin := sum_le_sum (s := E) (fun i _ => h i)
    rw [← mul_sum] at hmin
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hE)]
  intro E
  have hc := half Eᶜ
  have H := E.sum_add_sum_compl p
  have J := E.sum_add_sum_compl r
  rw [hp₁] at H
  rw [hr₁] at J
  exact abs_le.mpr ⟨by linarith [half E], by linarith⟩

/-- The actual positive-collision law differs from the coherent shift sampler by at most 4tq. -/
theorem physical_tv (a b : ZMod N → Bool) {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1)
    (t : ℕ) : WithinTV (law (evolve q (initial a b) t)) (ideal a b t) (4*t*q) := by
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  apply tv_of_minorant (hp₁ := law_sum _) (hr₁ := ballistic_law a b t ▸ law_sum _)
  · rintro (_ | ⟨x,c⟩)
    · exact le_rfl
    · dsimp [ideal]; split <;> positivity
  · positivity
  · intro o
    have H := law_nonneg a b hq h1 t o
    cases o with
    | none => simpa [ideal] using H
    | some p =>
      rcases p with ⟨x,c⟩
      by_cases hc : c = parity a b t x
      · subst c
        simp only [ideal, ite_true, law]
        rw [le_div_iff₀ (by positivity : (0:ℝ) < 4*N)]
        convert correct_weight a b hq h1 t x using 1
        field_simp
      · simpa [ideal,hc] using H

/-- At the promised rate and every admissible delayed time the TV bound is below 1/50. -/
theorem promised_tv (a b : ZMod N → Bool) (t : Fin (N/2)) :
    WithinTV (law (evolve (1/(100*N)) (initial a b) t.val)) (ideal a b t.val) (1/50) := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hT : (2:ℝ)*t.val < N := by exact_mod_cast (show 2*t.val < N by omega)
  have h := physical_tv a b (q := 1/(100*N)) (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith)) t.val
  intro E
  apply (h E).trans
  rw [show (4:ℝ)*t.val*(1/(100*N)) = (4*t.val)/(100*N) by ring, div_le_iff₀ (by positivity)]
  linarith

end
end QuantumFluidAdvantage.DelayedLatticeMemory
