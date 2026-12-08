module
public import DraftFlow.MixedBorn
namespace DraftFlow.Quantum
@[expose] public section
open Finset Qatlib.Concepts.PeriodSampling.OrderRecovery DraftFlow.Spectrum

/-- The left-hand sum is exactly the probability of 32 independently drawn
pairs all missing the good event, including zero-probability measurement bins. -/
theorem independent_failure {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (wp : ∀ i,0≤w i) (wn : ∑ i,w i=1) (G : Finset α)
    (mass : 0.038 ≤ ∑ i ∈ G,w i) :
    (∑ tape : Fin 32 → α, ∏ i, (if tape i∈G then 0 else w (tape i))) < 1/3 := by
  let miss := fun x : α => if x∈G then 0 else w x
  have not_event : (∑ i, miss i) = ∑ i ∈ Gᶜ,w i := by
    have cmp : univ.filter (fun x => x∉G) = Gᶜ := by ext; simp
    simp [miss,Finset.sum_ite,cmp]
  have add := sum_add_sum_compl G w
  have le : (∑ i,miss i) ≤ 1-0.038 := by rw [not_event]; linarith
  have nn : 0≤∑ i,miss i := sum_nonneg fun i _ => by dsimp [miss]; split <;> simp [wp]
  change (∑ tape : Fin 32 → α, ∏ i, miss (tape i)) < 1/3
  rw [← Fintype.sum_pow]
  exact (pow_le_pow_left₀ nn le 32).trans_lt (by norm_num)

/-- Operational probability statement for the 64 frequency measurements:
the probability of at least one exact decoded order exceeds 2/3. -/
theorem recovered_in_32_pairs (N M : ℕ) [NeZero N] (a : (ZMod N)ˣ) (hM : 0<M)
    (hN : 1<N) (r : 1<orderOf a) (clock : 2*N^2<M) (β : ℝ) (bl : 0≤β) (bu : β≤0.45)
    (obs : Fin M → ℝ) (op : ∀ i, 0≤obs i) (onorm : ∑ i, obs i=1)
    (accuracy : tv obs (fun i => (if i.val=0 then β else 0)+(1-β)*(modularOrderLaw N M a hM).prob i)≤0.005) :
    2/3 < 1-(∑ tape : Fin 32 → Fin M × Fin M, ∏ i,
      (if (pairLCMOrderDecode N M a (tape i)).1=some (orderOf a) then 0
       else obs (tape i).1 * obs (tape i).2)) := by
  let G := univ.filter (fun ij : Fin M × Fin M => (pairLCMOrderDecode N M a ij).1=some (orderOf a))
  have good := mixed_pair N M a hM hN r clock β bl bu obs op onorm accuracy
  have fail := independent_failure (fun ij : Fin M × Fin M => obs ij.1*obs ij.2)
    (fun i => mul_nonneg (op _) (op _)) (by simp [Fintype.sum_prod_type,← mul_sum,onorm]) G good
  simp only [G,mem_filter,mem_univ,true_and] at fail
  linarith

theorem least_verified {H : Type*} [Monoid H] [DecidableEq H] (a : H) (candidates : Finset ℕ)
    (rpos : 0<orderOf a) (hit : orderOf a∈candidates) :
    let valid := candidates.filter (fun k => 0<k ∧ a^k=1)
    ∃ h : valid.Nonempty, valid.min' h=orderOf a := by
  intro valid
  have mem : orderOf a∈valid := mem_filter.mpr ⟨hit,rpos,pow_orderOf_eq_one a⟩
  refine ⟨⟨_,mem⟩, le_antisymm (min'_le _ _ mem) ?_⟩
  obtain ⟨_,hk,ho⟩ := mem_filter.mp (min'_mem valid ⟨_,mem⟩)
  exact Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one ho)

end
end DraftFlow.Quantum
