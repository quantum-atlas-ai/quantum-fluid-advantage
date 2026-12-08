module
public import DraftFlow.Amplification
public import DraftFlow.PhysicalSpacing

namespace DraftFlow.Quantum
@[expose] public section
open Finset DraftFlow.Spectrum Qatlib.Concepts.PeriodSampling.OrderRecovery

/-- A capped rejection sampler assigns an arbitrary normalized output law to a
timeout. The whole timeout mass is charged to total variation. -/
theorem timeout_tv {ι : Type*} [Fintype ι] (p f target : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) (pn : ∑ i, p i = 1)
    (fnorm : ∑ i, f i = 1) (s : ℝ) (hs : 0 ≤ s) :
    tv (fun i => (1-s)*p i+s*f i) target ≤ tv p target+s := by
  have point (i : ι) : |(1-s)*p i+s*f i-target i| ≤
      |p i-target i| + s*(f i+p i) := by
    rw [show (1-s)*p i+s*f i-target i = p i-target i+s*(f i-p i) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hs]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (by simpa only [abs_of_nonneg (hf i), abs_of_nonneg (hp i)] using (abs_sub (f i) (p i))) hs) _
  have total := sum_le_sum (s:=univ) (fun i _ => point i)
  simp only [sum_add_distrib,← mul_sum,sum_add_distrib,fnorm,pn] at total
  unfold tv
  linarith

/-- A finite preparation budget per frequency, followed by the 32 independent
pair decoder. The input p is the physical law conditional on acceptance. -/
theorem capped_density_readout (N M : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hM : 0<M) (hN : 1<N) (r : 1<orderOf a) (clock : 2*N^2<M)
    (p f : Fin M → ℝ) (hp : ∀ i,0≤p i) (hf : ∀ i,0≤f i)
    (pn : ∑ i,p i=1) (fnorm : ∑ i,f i=1) (accept : ℝ)
    (lo : 0.06≤accept) (hi : accept≤1)
    (accurate : tv p (fun i => (if i.val=0 then DraftFlow.Vortex.beta else 0)+
        (1-DraftFlow.Vortex.beta)*(modularOrderLaw N M a hM).prob i) ≤ 0.004) :
    let s := (1-accept)^160
    let obs := fun i => (1-s)*p i+s*f i
    2/3 < 1-(∑ tape : Fin 32 → Fin M × Fin M, ∏ i,
      (if (pairLCMOrderDecode N M a (tape i)).1=some (orderOf a) then 0
       else obs (tape i).1 * obs (tape i).2)) := by
  intro s obs
  have h₀ : 0 ≤ s := pow_nonneg (by linarith) _
  have h₁ : s ≤ 0.001 := (pow_le_pow_left₀ (by linarith) (by linarith : 1-accept ≤ 0.94) 160).trans (by norm_num)
  apply recovered_in_32_pairs N M a hM hN r clock DraftFlow.Vortex.beta
    (by rw [DraftFlow.Vortex.beta_eq]; norm_num) (by rw [DraftFlow.Vortex.beta_eq]; norm_num) obs
  · exact fun i => add_nonneg (mul_nonneg (by linarith) (hp i)) (mul_nonneg h₀ (hf i))
  · simp only [obs,sum_add_distrib,← mul_sum,pn,fnorm,mul_one]; ring
  · exact (timeout_tv p f _ hp hf pn fnorm s h₀).trans (by linarith)

end
end DraftFlow.Quantum
