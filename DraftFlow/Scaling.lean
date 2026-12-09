module
public import DraftFlow.Scalar
public import Mathlib.Analysis.Real.Sqrt
namespace DraftFlow.Scaling
@[expose] public section

/-- Squared normalization times inverse physical-sector success probability. -/
noncomputable def costSq (b R s : ℝ) := (max 1 (b*s))^2 * (1+(R/s)^2)

theorem sector_probability (U V s : ℝ) (hu : 0<U) (hs : 0<s) :
    U^2/(U^2+(V/s)^2) = 1/(1+((V/U)/s)^2) := by
  have h : 0<U^2+(V/s)^2 := by positivity
  have h' : 0<1+((V/U)/s)^2 := by positivity
  field_simp

theorem optimum (b R s : ℝ) (hb : 0<b) (hs : 0<s) :
    1+(b*R)^2 ≤ costSq b R s ∧ costSq b R (1/b)=1+(b*R)^2 := by
  constructor
  · have h1 : (1:ℝ) ≤ max 1 (b*s) := le_max_left _ _
    have h2 : b*s ≤ max 1 (b*s) := le_max_right _ _
    have hh := mul_self_le_mul_self (by positivity : 0≤b*s) h2
    have hh1 := mul_self_le_mul_self zero_le_one h1
    have h := mul_le_mul_of_nonneg_right hh (sq_nonneg (R/s))
    have cancel : (b*s)*(b*s)*(R/s)^2=(b*R)^2 := by field_simp
    rw [cancel] at h
    unfold costSq
    nlinarith
  · have e : b*(1/b)=1 := by field_simp
    unfold costSq
    rw [e,max_self]
    field_simp

/-- A repeated tile with norm ratio squared k*R² forces a cost growing as √k. -/
theorem repeat_floor (k : ℕ) (b R Rk s : ℝ) (hb : 0<b) (hs : 0<s)
    (tile : Rk^2=k*R^2) :
    Real.sqrt k * |b*R| ≤ Real.sqrt (costSq b Rk s) := by
  have h := (optimum b Rk s hb hs).1
  have comp : (k:ℝ)*(b*R)^2 ≤ costSq b Rk s := by nlinarith [congrArg (fun x : ℝ => b^2*x) tile]
  have out := Real.sqrt_le_sqrt comp
  rwa [Real.sqrt_mul (by positivity : 0≤(k:ℝ)),Real.sqrt_sq_eq_abs] at out

end
end DraftFlow.Scaling
