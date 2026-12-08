module
public import DraftFlow.Impulse

namespace DraftFlow.Shear
@[expose] public section
open Real Finset

private theorem scaled_stencil (A θ j : ℝ) :
    (A*sineAt θ (j-1)+4*(A*sineAt θ j)+A*sineAt θ (j+1))/6 =
    (A*eigen θ)*sineAt θ j := by linear_combination A * stencil_mode θ j

private theorem sweep_mode (A θ : ℝ) (j h : ℕ)
    (boundary : sineAt θ ((j:ℝ)+h+1) = -sineAt θ ((j:ℝ)+h)) :
    sweep (A*sineAt θ (j-1)) (A*sineAt θ j)
      (sample (fun i => A*sineAt θ i) (j+1) h) =
      sample (fun i => (A*eigen θ)*sineAt θ i) j (h+1) := by
  induction h generalizing j with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at boundary
    simp only [sample,sweep,List.cons.injEq,and_true]
    have eqn := scaled_stencil A θ j
    rw [boundary] at eqn
    linarith
  | succ h ih =>
    simp only [sample,sweep,List.cons.injEq]
    constructor
    · simpa only [Nat.cast_add,Nat.cast_one] using scaled_stencil A θ j
    · have eqn := ih (j+1) (by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_succ,
        add_assoc,add_comm,add_left_comm] using boundary)
      simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right, sample] using eqn

theorem fundamental_evolves (A : ℝ) {H : ℕ} (hp : 0<H) (t : ℕ) :
    evolve (sample (fun i => A*sineAt (π/H) i) 0 H) t =
    sample (fun i => (A*(eigen (π/H))^t)*sineAt (π/H) i) 0 H := by
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
    rw [evolve,ih]
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    let θ := π/((h+1:ℕ):ℝ)
    have hR := right_ghost (H := h+1) hp 1
    have bd : sineAt θ ((0:ℝ)+h+1) = -sineAt θ ((0:ℝ)+h) := by
      simpa [θ,Nat.cast_succ] using hR
    have e := sweep_mode (A*(eigen θ)^t) θ 0 h (by simpa only [Nat.cast_zero] using bd)
    simp only [Nat.cast_zero,zero_sub,left_ghost] at e
    rw [pow_succ,← mul_assoc]
    simpa only [θ, sample, step, mul_neg,Nat.cast_zero] using e

private theorem sample_sum_nat (f : ℕ → ℝ) (j h : ℕ) :
    (sample f j h).sum=∑ i ∈ range h, f (j+i) := by
  induction h generalizing j with
  | zero => simp [sample]
  | succ h ih =>
    rw [sum_range_succ']
    simp [sample,ih,Nat.add_left_comm,add_comm]

theorem sine_sum {H : ℕ} (hh : 0<H) :
    (2*sin (π/H/2))*(∑ i ∈ range H, sineAt (π/H) i) = 2 := by
  let θ := π/(H:ℝ)
  have hp : (0:ℝ)<H := by exact_mod_cast hh
  have term (i : ℕ) : 2*sin (θ/2)*sineAt θ i =
      cos (θ*i)-cos (θ*(i+1)) := by
    have e1 : θ*i=θ*(i+1/2)-θ/2 := by ring
    have e2 : θ*(i+1)=θ*(i+1/2)+θ/2 := by ring
    unfold sineAt
    rw [e1,e2,cos_sub,cos_add]; ring
  change (2*sin (θ/2))*(∑ i ∈ range H, sineAt θ i) = 2
  rw [mul_sum]
  simp_rw [term]
  have tele (k : ℕ) : ∑ i ∈ range k, (cos (θ*i)-cos (θ*(i+1))) = 1-cos (θ*k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; push_cast; ring
  rw [tele,show θ*H=π by dsimp [θ]; field_simp,cos_pi]; norm_num

noncomputable def baseline (A : ℝ) (H : ℕ) :=
  forceSum (sample (fun j => A*sineAt (π/H) j) 0 H) (H^2)

theorem baseline_formula (A : ℝ) {H : ℕ} (hh : 0<H) :
    baseline A H = A*(1-(eigen (π/H))^(H^2))*(∑ i ∈ range H, sineAt (π/H) i) := by
  rw [baseline,forceSum,cumulative_impulse,fundamental_evolves _ hh]
  simp only [sample_sum_nat,
    zero_add,← mul_sum]
  ring

theorem baseline_lower (A : ℝ) (ha : 0<A) {H : ℕ} (hh : 0<H) :
    A*H/6 < baseline A H := by
  have hp : (0:ℝ)<H := by exact_mod_cast hh
  let S := ∑ i ∈ range H, sineAt (π/H) i
  have id := sine_sum hh
  have sp : 0<sin (π/H/2) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    have h1 : (1:ℝ) ≤ H := by exact_mod_cast hh
    have : π/(H:ℝ) ≤ π := (div_le_iff₀ hp).2 (by nlinarith [mul_le_mul_of_nonneg_left h1 pi_pos.le])
    linarith [pi_pos]
  have spos : 0<S := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤2*sin (π/H/2) by positivity) hn]
  have low : (H:ℝ)/2 ≤ S := by
    have sl := sin_le (by positivity : (0:ℝ) ≤ π/H/2)
    have h := mul_le_mul_of_nonneg_right sl spos.le
    change 2*sin (π/H/2)*S=2 at id
    have h' : 2 ≤ (π/H)*S := by linarith
    have ht := mul_le_mul_of_nonneg_right h' hp.le
    have cancel : π/H*S*H=π*S := by field_simp
    rw [cancel] at ht
    nlinarith [mul_le_mul_of_nonneg_right pi_le_four spos.le]
  have damp := gaussian_damping (k:=1) hh hh
  norm_num at damp
  have expbd : exp (-(2/3:ℝ)) ≤ 3/5 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    linarith [Real.add_one_le_exp (2/3:ℝ)]
  have lam : (eigen (π/H))^(H^2) ≤ 3/5 := by exact damp.trans expbd
  rw [baseline_formula A hh]
  change _ < A*_ * S
  nlinarith [mul_le_mul_of_nonneg_right lam (mul_nonneg ha.le spos.le),
    mul_le_mul_of_nonneg_left low ha.le, mul_pos ha hp]

/-- Reduction for the actual cumulative wall impulse, with no kernel estimate
assumed. The normalizer is the computable single-mode baseline. -/
theorem wall_recovers_coarse {G : Type*} [Monoid G] [DecidableEq G] (a : G) (H m : ℕ)
    (hr : 0<orderOf a) (hm : orderOf a≤m) (hh : 65536*m^2≤H) (A v : ℝ) (ha : 0<A)
    (readout : |v-forceSum (sample (fun i =>
      A*sineAt (π/H) i * ((if a^i=1 then 1 else 0 : ℕ):ℝ)) 0 H) (H^2)| ≤ 21*A) :
    DraftFlow.decode (v/baseline A H) = orderOf a := by
  have mp : (0:ℝ)<m := by exact_mod_cast hr.trans_le hm
  have hH : 0<H := lt_of_lt_of_le (by have : 0<m := hr.trans_le hm; positivity) hh
  have hR : 65536*(m:ℝ)^2≤H := by exact_mod_cast hh
  have F := baseline_lower A ha hH
  have fp : 0 < baseline A H := lt_trans (by positivity) F
  have d := impulse_comb a H (H^2) hH hr A ha.le
  change |_- (1/(orderOf a:ℝ))*baseline A H| ≤ _ at d
  have e := (abs_sub_le v _ _).trans (add_le_add readout d)
  apply DraftFlow.decode_close hr hm
  rw [show v/baseline A H-1/(orderOf a:ℝ) =
     (v-1/(orderOf a:ℝ)*baseline A H)/baseline A H by field_simp, abs_div,abs_of_pos fp,
     div_lt_div_iff₀ fp (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right e (show 0≤4*(m:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_left hR ha.le]

theorem wall_recovers {G : Type*} [Monoid G] [DecidableEq G] (a : G) (H m : ℕ)
    (hr : 0<orderOf a) (hm : orderOf a≤m) (hh : 65536*m^2≤H) (A v : ℝ) (ha : 0<A)
    (readout : |v-forceSum (sample (fun i =>
      A*sineAt (π/H) i * ((if a^i=1 then 1 else 0 : ℕ):ℝ)) 0 H) (H^2)| ≤ A/100) :
    DraftFlow.decode (v/baseline A H) = orderOf a := by
  apply wall_recovers_coarse a H m hr hm hh A v ha
  exact readout.trans (by linarith)

/-- A scalar computed from the order and a single eigenmode approximates the
physical wall impulse. One amplitude unit of numerical evaluation error is allowed. -/
theorem forward_coarse {G : Type*} [Monoid G] [DecidableEq G] (a : G) (H : ℕ)
    (hp : 0<H) (hr : 0<orderOf a) (A v : ℝ) (ha : 0≤A)
    (approximation : |v-(1/(orderOf a:ℝ))*baseline A H|≤A) :
    |v-forceSum (sample (fun i =>
      A*sineAt (π/H) i * ((if a^i=1 then 1 else 0 : ℕ):ℝ)) 0 H) (H^2)| ≤ 21*A := by
  have d := impulse_comb a H (H^2) hp hr A ha
  change |_- (1/(orderOf a:ℝ))*baseline A H| ≤ _ at d
  rw [abs_sub_comm] at d
  exact (abs_sub_le v _ _).trans ((add_le_add approximation d).trans (by linarith))

theorem baseline_closed (A : ℝ) {H : ℕ} (hh : 0<H) :
    baseline A H = A*(1-(eigen (π/H))^(H^2))/sin (π/H/2) := by
  have eqn := sine_sum hh
  have nz : sin (π/H/2) ≠ 0 := by intro hz; rw [hz] at eqn; linarith
  rw [baseline_formula A hh,eq_div_iff nz]
  linear_combination (A*(1-(eigen (π/H))^(H^2))/2)*eqn

end
end DraftFlow.Shear
