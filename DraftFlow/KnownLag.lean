module
public import DraftFlow.Lattice

namespace DraftFlow.Vortex
@[expose] public section
open DraftFlow.Spectrum

/-- Two modular powers evaluate any specified cell lag of the evolved density,
including the seam contribution, without computing the multiplicative order. -/
theorem measured_at_known_lag {m : ℕ} [NeZero m] (n Q : ℕ) (a : (ZMod m)ˣ)
    (hm : m ≤ 2^n) (hQ : 0<Q) (d : ℕ) (hd : d≤Q) :
    measured n Q a d = beta+(1-beta)*
      (((Q-d : ℕ):ℝ)*(if a^d=1 then (1:ℝ) else 0)
        +(d:ℝ)*(if a^(Q-d)=1 then (1:ℝ) else 0))/Q := by
  rw [measured_eq n Q a d hd,physical_eq n Q hQ a d]
  unfold correlation
  rw [cyclic_detector a n _ (code_inj n hm) Q d hd]
  simp only [orderOf_dvd_iff_pow_eq_one]
end
end DraftFlow.Vortex
