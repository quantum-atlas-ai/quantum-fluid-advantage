module
public import DraftFlow.Laws
public import Mathlib.Algebra.BigOperators.Field

namespace DraftFlow.Spectrum
@[expose] public section
open Finset

/-- S1, lines 62–71: the complete capped law charges exactly the fallback
fraction of TV when the accepted branch samples the target law. -/
theorem fallback_tv_exact {ι : Type*} [Fintype ι] (p f : ι → ℝ)
    (s : ℝ) (hs : 0 ≤ s) :
    tv (fun i => (1-s)*p i+s*f i) p = s*tv f p := by
  unfold tv
  have point (i : ι) : |(1-s)*p i+s*f i-p i| = s*|f i-p i| := by
    rw [show (1-s)*p i+s*f i-p i = s*(f i-p i) by ring, abs_mul, abs_of_nonneg hs]
  simp_rw [point, ← mul_sum]
  ring

/-- A finite detector maps each output to a public label, including a rejection
label when one is present. -/
noncomputable def pushLaw {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (label : ι → κ) (p : ι → ℝ) (k : κ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => label i = k), p i

/-- S2, line 81: reporting only the detector label contracts complete-law TV. -/
theorem pushLaw_tv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (label : ι → κ) (p q : ι → ℝ) :
    tv (pushLaw label p) (pushLaw label q) ≤ tv p q := by
  unfold tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ k : κ, ∑ i ∈ univ.filter (fun i => label i = k), |p i-q i| := by
      apply sum_le_sum
      intro k _
      simpa only [pushLaw, sum_sub_distrib] using
        (Finset.abs_sum_le_sum_abs (fun i => p i-q i)
          (univ.filter (fun i => label i = k)))
    _ = _ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp [eq_comm]

/-- S2 line 87 and S3 line 118: the normalized label error is at most
unnormalized L1 error divided by the true detection mass. -/
theorem normalization_tv {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hp0 : 0 < ∑ i, p i) (hq0 : 0 < ∑ i, q i) :
    tv (fun i => p i/(∑ j, p j)) (fun i => q i/(∑ j, q j)) ≤
      (∑ i, |p i-q i|)/(∑ j, p j) := by
  let a := ∑ i, p i
  let b := ∑ i, q i
  have ha : 0 < a := hp0
  have hb : 0 < b := hq0
  have point (i : ι) :
      |p i/a-q i/b| ≤ |p i-q i|/a + |b-a|/(a*b)*q i := by
    rw [show p i/a-q i/b = (p i-q i)/a+((b-a)/(a*b))*q i by
      field_simp [ha.ne', hb.ne']
      ring]
    simpa only [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (mul_pos ha hb),
      abs_of_nonneg (hq i)] using abs_add_le ((p i-q i)/a) (((b-a)/(a*b))*q i)
  have total := sum_le_sum (s := (univ : Finset ι)) (fun i _ => point i)
  simp only [sum_add_distrib, ← sum_div, ← mul_sum] at total
  change (∑ i, |p i/a-q i/b|) ≤ (∑ i, |p i-q i|)/a + |b-a|/(a*b)*b at total
  rw [show |b-a|/(a*b)*b = |b-a|/a by field_simp [ha.ne', hb.ne']] at total
  have gap : |b-a| ≤ ∑ i, |p i-q i| := by
    rw [abs_sub_comm, show a-b = ∑ i, (p i-q i) by simp [a,b,sum_sub_distrib]]
    exact Finset.abs_sum_le_sum_abs _ _
  have e := div_le_div_of_nonneg_right gap ha.le
  change (∑ i, |p i/a-q i/b|)/2 ≤ _
  linarith

end
end DraftFlow.Spectrum
