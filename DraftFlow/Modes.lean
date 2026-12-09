module
public import DraftFlow.Shear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
namespace DraftFlow.Shear
@[expose] public section
open Real Finset

/-- Frequency of a half-grid sine and the three-point stencil eigenvalue. -/
noncomputable def sineAt (θ j : ℝ) := sin (θ*(j+1/2))
noncomputable def eigen (θ : ℝ) := (2+cos θ)/3

theorem stencil_mode (θ j : ℝ) :
    (sineAt θ (j-1)+4*sineAt θ j+sineAt θ (j+1))/6=eigen θ*sineAt θ j := by
  have e₁ : θ*(j-1+1/2)=θ*(j+1/2)-θ := by ring
  have e₂ : θ*(j+1+1/2)=θ*(j+1/2)+θ := by ring
  simp only [sineAt,eigen,e₁,e₂, sin_add, sin_sub]
  ring

theorem left_ghost (θ : ℝ) : sineAt θ (-1) = -sineAt θ 0 := by
  unfold sineAt
  rw [← sin_neg]; congr 1; ring

theorem right_ghost {H : ℕ} (hH : 0<H) (k : ℕ) :
    sineAt (π*k/H) H = -sineAt (π*k/H) (H-1) := by
  have hp : (0:ℝ)<H := by exact_mod_cast hH
  have ep : π*(k:ℝ)/H*(H+1/2)=k*π+π*k/H/2 := by field_simp
  have em : π*(k:ℝ)/H*(H-1+1/2)=k*π-π*k/H/2 := by field_simp; ring
  simp only [sineAt,ep,em,sin_add,sin_sub,sin_nat_mul_pi,zero_mul,zero_add,zero_sub,neg_neg]

theorem gaussian_damping {H k : ℕ} (hH : 0<H) (hk : k≤H) :
    (eigen (π*k/H))^(H^2) ≤ exp (-(2*(k:ℝ)^2)/3) := by
  have hp : (0:ℝ)<H := by exact_mod_cast hH
  have rat : (k:ℝ)/H ≤ 1 := (div_le_one hp).2 (by exact_mod_cast hk)
  have si := le_sin_mul (show (0:ℝ)≤(k:ℝ)/H by positivity) rat
  let x := π/2*((k:ℝ)/H)
  have sx : (k:ℝ)/H ≤ sin x := si
  have nn : 0≤sin x := le_trans (by positivity : 0≤(k:ℝ)/H) sx
  have ang : π*(k:ℝ)/H = 2*x := by dsimp [x]; ring
  have lambda : eigen (π*k/H) = 1 - (2/3:ℝ)*(sin x)^2 := by
    rw [eigen,ang,cos_two_mul]; nlinarith [sin_sq_add_cos_sq x]
  have pos : 0≤eigen (π*k/H) := by
    unfold eigen; linarith [neg_one_le_cos (π*k/H)]
  have stepBound : eigen (π*k/H) ≤ exp (-(2/3)*((k:ℝ)/H)^2) := by
    rw [lambda]
    have sq := pow_le_pow_left₀ (show 0≤(k:ℝ)/H by positivity) sx 2
    linarith [Real.add_one_le_exp (-(2/3)*((k:ℝ)/H)^2)]
  calc
    _ ≤ (exp (-(2/3)*((k:ℝ)/H)^2))^(H^2) := pow_le_pow_left₀ pos stepBound _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp

/-- Discrete derivative bound for each weighted modal term. -/
theorem mode_variation (u θ j : ℝ) :
    |sineAt θ (j+1)*sineAt u (j+1) - sineAt θ j*sineAt u j| ≤ |θ|+|u| := by
  have lip (a : ℝ) : |sineAt a (j+1)-sineAt a j| ≤ |a| := by
    apply (abs_sin_sub_sin_le _ _).trans
    rw [show a*(j+1+1/2)-a*(j+1/2)=a by ring]
  have bound (a v : ℝ) : |sineAt a v| ≤ 1 := abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩
  rw [show sineAt θ (j+1)*sineAt u (j+1) - sineAt θ j*sineAt u j =
    (sineAt θ (j+1)-sineAt θ j)*sineAt u (j+1)+sineAt θ j*(sineAt u (j+1)-sineAt u j) by ring]
  apply (abs_add_le ..).trans
  simp only [abs_mul]
  exact add_le_add (by simpa using mul_le_mul (lip θ) (bound u _) (abs_nonneg _) (abs_nonneg θ))
    (by simpa using mul_le_mul (bound θ j) (lip u) (abs_nonneg _) zero_le_one)

end
end DraftFlow.Shear
