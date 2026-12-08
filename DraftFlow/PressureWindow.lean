module
public import DraftFlow.SumFrequency
namespace DraftFlow.Acoustics
@[expose] public section
open Real MeasureTheory
/-- Integrating any physically admissible perturbed response over the full
observation window preserves the negative sum-frequency line. -/
theorem full_window (p : ℝ → ℝ)
    (integrable : IntervalIntegrable (fun x => p x*cos (3*x)) MeasureTheory.volume 0 (2*π))
    (error : ∀ x, |p x-(-cos x*cos (2*x)/2)| ≤ 78/4096) :
    |(∫ x in (0:ℝ)..2*π, p x*cos (3*x))/π+1/4| ≤ 156/4096 := by
  let f := fun x : ℝ => cos x*cos (2*x)*cos (3*x)
  have lim := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=2*π)
    (f:= fun x => p x*cos (3*x)-(-1/2)*f x) (C:=78/4096) (fun x _ => by
      rw [Real.norm_eq_abs,show p x*cos (3*x)-(-1/2)*f x =
        (p x-(-cos x*cos (2*x)/2))*cos (3*x) by dsimp [f]; ring,abs_mul]
      simpa using mul_le_mul (error x) (abs_cos_le_one _) (abs_nonneg _) (by norm_num))
  have fi : Continuous f := by dsimp [f]; fun_prop
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub integrable
    ((fi.const_mul (-1/2)).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    sub_zero, abs_of_pos (by positivity : 0<2*π)] at lim
  have fac : (∫ x in (0:ℝ)..2*π, f x) = 1/2*π := (div_eq_iff pi_pos.ne').mp projection
  rw [fac] at lim
  rw [show (∫ x in (0:ℝ)..2*π, p x*cos (3*x))/π+1/4 =
    ((∫ x in (0:ℝ)..2*π, p x*cos (3*x))-(-1/2)*(1/2*π))/π by field_simp; ring,
    abs_div,abs_of_pos pi_pos,div_le_iff₀ pi_pos]
  linarith
end
end DraftFlow.Acoustics
