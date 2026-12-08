module
public import DraftFlow.Acoustic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace DraftFlow.Acoustics
@[expose] public section
open Real MeasureTheory

theorem harmonic_identity (s : ℝ) :
    4*(cos s*cos (2*s)*cos (3*s)) = 1+cos (2*s)+cos (4*s)+cos (6*s) := by
  have ab := two_mul_cos_mul_cos s (2*s)
  rw [show s-2*s = -s by ring, cos_neg, show s+2*s=3*s by ring] at ab
  have bc := two_mul_cos_mul_cos s (3*s)
  rw [show s-3*s = -(2*s) by ring,cos_neg,show s+3*s=4*s by ring] at bc
  have cc := two_mul_cos_mul_cos (3*s) (3*s)
  rw [sub_self,cos_zero,show 3*s+3*s=6*s by ring] at cc
  linear_combination 2*cos (3*s)*ab + bc + cc

private theorem harmonic_zero (n : ℕ) (hn : 0<n) :
    (∫ x in (0:ℝ)..2*π, cos ((n:ℝ)*x))=0 := by
  have hp : (n:ℝ)≠0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left _ hp,integral_cos,mul_zero,sin_zero,
    show (n:ℝ)*(2*π)=((n*2:ℕ):ℝ)*π by push_cast; ring, sin_nat_mul_pi]
  simp

/-- The normalized projection of the product of the two source harmonics
onto their sum frequency over an exact full observation period. -/
theorem projection :
    (∫ x in (0:ℝ)..2*π, cos x*cos (2*x)*cos (3*x))/π=1/2 := by
  have expr : (fun x : ℝ => 4*(cos x*cos (2*x)*cos (3*x))) =
      fun x => 1+cos (2*x)+cos (4*x)+cos (6*x) := funext harmonic_identity
  have z (k : ℕ) (hk : 0<k) := harmonic_zero k hk
  have I (k : ℝ) : IntervalIntegrable (fun x : ℝ => cos (k*x)) MeasureTheory.volume 0 (2*π) :=
    (show Continuous (fun x : ℝ => cos (k*x)) by fun_prop).intervalIntegrable _ _
  have h := congrArg (fun f : ℝ → ℝ => ∫ x in (0:ℝ)..2*π, f x) expr
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((intervalIntegrable_const.add (I 2)).add (I 4)) (I 6),intervalIntegral.integral_add
    (intervalIntegrable_const.add (I 2)) (I 4),intervalIntegral.integral_add
    intervalIntegrable_const (I 2)] at h
  have z2 := z 2 (by decide)
  have z4 := z 4 (by decide)
  have z6 := z 6 (by decide)
  norm_num only [Nat.cast_ofNat] at z2 z4 z6
  rw [z2,z4,z6,intervalIntegral.integral_const] at h
  simp only [sub_zero,smul_eq_mul,mul_one,add_zero] at h
  apply (div_eq_iff pi_pos.ne').2
  linarith

theorem pressure_perturbation (D U V f g h : ℝ) (hh : 0≤h) (hu : |U|≤1) (hg : |g|≤1)
    (hv : |V|≤1) (hD : |D-2|≤2*h) (hf : |U-f|≤97*h) (hG : |V-g|≤57*h) :
    |(-D*U*V/4) - (-2*f*g/4)| ≤ 78*h := by
  have diff : D*U*V-2*f*g=(D-2)*U*V+2*U*(V-g)+2*(U-f)*g := by ring
  have one := mul_le_mul hD hu (abs_nonneg _) (by positivity)
  have two := mul_le_mul one hv (abs_nonneg _) (by positivity)
  have three := mul_le_mul hu hG (abs_nonneg _) zero_le_one
  have four := mul_le_mul hf hg (abs_nonneg _) (by positivity)
  rw [show -D*U*V/4- -2*f*g/4 = -(D*U*V-2*f*g)/4 by ring, abs_div,abs_neg,diff]
  have tri := abs_add_le ((D-2)*U*V+2*U*(V-g)) (2*(U-f)*g)
  have tri' := abs_add_le ((D-2)*U*V) (2*U*(V-g))
  norm_num [abs_mul] at tri tri' ⊢
  nlinarith

end
end DraftFlow.Acoustics
