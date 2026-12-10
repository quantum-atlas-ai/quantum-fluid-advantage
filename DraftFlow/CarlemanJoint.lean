module
public import DraftFlow.Scaling

namespace DraftFlow.Scaling
@[expose] public section
open Finset

noncomputable def mass {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, (x i)^2

theorem tensor_mass {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    mass (fun ij : ι × ι => x ij.1*x ij.2) = (mass x)^2 := by
  unfold mass
  rw [Fintype.sum_prod_type]
  simp_rw [mul_pow, ← mul_sum, ← sum_mul, pow_two]

theorem repeat_mass {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → ℝ) :
    mass (fun ij : κ × ι => x ij.2) = (Fintype.card κ:ℝ)*mass x := by
  unfold mass
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]

noncomputable def inputMass (g s : ℝ) : ℝ := g+g^2/s^2

/-- Here g and u are squared norms. Keep the all-steps block-encoding
normalization in the joint success probability, as in S13. -/
noncomputable def joint (u g α s : ℝ) (t : ℕ) : ℝ :=
  u/(α^(2*t)*inputMass g s)

theorem joint_from_conditional (u v g α s : ℝ) (t : ℕ) (hu : 0<u) :
    let output := u+v^2/s^2
    (output/(α^(2*t)*inputMass g s))*(u/output) = joint u g α s t := by
  intro output
  have hp : 0 < output := add_pos_of_pos_of_nonneg hu (div_nonneg (sq_nonneg v) (sq_nonneg s))
  unfold joint
  calc
    _ = (output*(u/output))/(α^(2*t)*inputMass g s) := by ring
    _ = _ := by
      rw [show output*(u/output)=u by field_simp [hp.ne']]

/-- S13 lines 385–389, squared inverse joint amplitude. Per-tile input
and output masses are G and U. This theorem handles all s>0, including
scales that change with the number of tile copies. -/
theorem inverse_joint_repeat_lower (k t : ℕ) (hk : 0<k) (ht : 1≤t)
    (G U α b s : ℝ) (hG : 0<G) (hU : 0<U) (hb : 0≤b) (hs : 0<s)
    (ha : 1≤α) (coupling : s*b ≤ α) :
    ((k:ℝ)*(b*G)^2)/U ≤ 1/joint (k*U) (k*G) α s t := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have ap : 0 < α := zero_lt_one.trans_le ha
  have g0 : 0 ≤ (k:ℝ)*G := by positivity
  have lower : s*b ≤ α^t := by
    calc
      s*b ≤ α := coupling
      _ = α^1 := (pow_one _).symm
      _ ≤ α^t := pow_le_pow_right₀ ha ht
  have sq : (s*b)^2 ≤ (α^t)^2 :=
    pow_le_pow_left₀ (mul_nonneg hs.le hb) lower 2
  have bound := mul_le_mul_of_nonneg_right sq (show 0 ≤ ((k:ℝ)*G)^2/s^2 by positivity)
  have hmul : (s*b)^2*(((k:ℝ)*G)^2/s^2) = (k:ℝ)^2*(b*G)^2 := by
    field_simp [hs.ne']
  rw [hmul, ← pow_mul, Nat.mul_comm t 2] at bound
  have nonneg : 0 ≤ α^(2*t)*((k:ℝ)*G) := mul_nonneg (pow_nonneg ap.le _) g0
  have raw : (k:ℝ)^2*(b*G)^2 ≤ α^(2*t)*inputMass (k*G) s := by
    unfold inputMass
    rw [mul_add]
    linarith
  have target := div_le_div_of_nonneg_right raw (mul_nonneg kp.le hU.le)
  unfold joint
  rw [one_div_div]
  convert target using 1
  field_simp [kp.ne', hU.ne']

/-- S13 matching upper bound for any fixed normalization at s=1. The constant
depends only on the per-tile masses, normalization and number of steps. -/
theorem inverse_joint_repeat_upper (k t : ℕ) (hk : 0<k)
    (G U α : ℝ) (hG : 0≤G) (hU : 0<U) (ha : 0≤α) :
    1/joint (k*U) (k*G) α 1 t ≤ (k:ℝ)*(α^(2*t)*(G+G^2)/U) := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold joint inputMass
  rw [one_div_div, one_pow, div_one]
  have eqn : α^(2*t)*((k:ℝ)*G+(k*G)^2)/(k*U) =
      α^(2*t)*(G+k*G^2)/U := by field_simp [kp.ne', hU.ne']
  rw [eqn]
  have h : G+(k:ℝ)*G^2 ≤ (k:ℝ)*(G+G^2) := by
    nlinarith [mul_le_mul_of_nonneg_right k1 hG]
  calc
    _ ≤ α^(2*t)*((k:ℝ)*(G+G^2))/U :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (pow_nonneg ha _)) hU.le
    _ = _ := by ring

end
end DraftFlow.Scaling
