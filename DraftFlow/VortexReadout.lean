module
public import DraftFlow.Vortex
public import Mathlib.Data.Nat.Totient
namespace DraftFlow.Vortex
@[expose] public section
open DraftFlow.Spectrum Finset

def bits : (n : ℕ) → ℕ → Word n
  | 0, _ => ()
  | n+1, x => (decide (x%2=1),bits n (x/2))

theorem bits_inj (n x y : ℕ) (hx : x<2^n) (hy : y<2^n) (h : bits n x=bits n y) : x=y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    have hh : (decide (x%2=1),bits n (x/2))=(decide (y%2=1),bits n (y/2)) := h
    have head : (x%2=1 ↔ y%2=1) := by simpa only [decide_eq_decide] using (show decide (x%2=1)=decide (y%2=1) from congrArg Prod.fst hh)
    have tail := congrArg Prod.snd hh
    rw [pow_succ] at hx hy
    have eqn := ih (x/2) (y/2) (by omega) (by omega) tail
    omega

def code {m : ℕ} (n : ℕ) (a : (ZMod m)ˣ) : Word n := bits n a.val.val

theorem code_inj {m : ℕ} [NeZero m] (n : ℕ) (hm : m≤2^n) : Function.Injective (code (m:=m) n) := by
  intro a b h
  apply Units.ext
  apply ZMod.val_injective
  exact bits_inj n _ _ (lt_of_lt_of_le (ZMod.val_lt _) hm) (lt_of_lt_of_le (ZMod.val_lt _) hm) h

noncomputable def correlation {m : ℕ} (n Q : ℕ) (a : (ZMod m)ˣ) (β : ℝ) (d : ℕ) :=
  β+(1-β)*(∑ x ∈ range Q, average n (fun y =>
    character n y (code n (a^x))*character n y (code n (a^(if x+d<Q then x+d else x+d-Q)))))/Q

/-- Uniform separation from 3/4 persists under readout error 1/5, including
the nonperiodic last-to-first seam on the finite physical torus. -/
theorem density_threshold {m : ℕ} [NeZero m] (n Q d : ℕ) (a : (ZMod m)ˣ)
    (hm : m≤2^n) (hQ : 0<Q) (hd : 12*d≤Q) (β obs : ℝ) (bl : 0.44≤β) (bu : β≤0.45)
    (err : |obs-correlation n Q a β d|≤1/5) : 3/4<obs ↔ orderOf a∣d := by
  have qp : (0:ℝ)<Q := by exact_mod_cast hQ
  have dq : d≤Q := by omega
  have small : 12*(d:ℝ) ≤ Q := by exact_mod_cast hd
  have den : 0 ≤ (d:ℝ)/Q := by positivity
  have hi : (d:ℝ)/Q≤1/12 := (div_le_iff₀ qp).2 (by linarith)
  unfold correlation at err
  rw [cyclic_detector a n _ (code_inj n hm) Q d dq, Nat.cast_sub dq] at err
  rw [abs_le] at err
  have plus : (1-β)*(Q:ℝ)/Q=1-β := by field_simp
  have minus : (1-β)*((Q:ℝ)-d)/Q=(1-β)*(1-(d:ℝ)/Q) := by field_simp
  have remd : (1-β)*(d:ℝ)/Q=(1-β)*((d:ℝ)/Q) := by ring
  have bound := mul_le_mul_of_nonneg_left hi (by linarith : 0≤1-β)
  by_cases t : orderOf a∣d <;> by_cases u : orderOf a∣(Q-d)
  all_goals simp [t,u,plus,minus,remd] at err ⊢; nlinarith

/-- The first accepted positive lag is the order; dividing the returned
lattice spacing by twelve gives the classical reduction on binary words. -/
theorem first_spacing {m : ℕ} [NeZero m] (n Q : ℕ) (a : (ZMod m)ˣ) (hm : m≤2^n)
    (hq : 0<Q) (large : 12*m≤Q) (β : ℝ) (bl : 0.44≤β) (bu : β≤0.45)
    (obs : ℕ → ℝ) (err : ∀ d<m, |obs d-correlation n Q a β d|≤1/5) (m1 : 1<m) :
    IsLeast {d : ℕ | 0<d ∧ d<m ∧ 3/4<obs d} (orderOf a) ∧
      (12*orderOf a)/12=orderOf a := by
  have rpos := orderOf_pos a
  have rlt := lt_of_le_of_lt (orderOf_le_card_univ (x:=a))
    (by rw [ZMod.card_units_eq_totient]; exact Nat.totient_lt m m1)
  have test (d : ℕ) (hh : d<m) := density_threshold n Q d a hm hq (by omega) β (obs d) bl bu (err d hh)
  refine ⟨⟨⟨rpos,rlt,(test _ rlt).2 dvd_rfl⟩,?_⟩,by omega⟩
  intro d hd
  exact Nat.le_of_dvd hd.1 ((test _ hd.2.1).1 hd.2.2)

end
end DraftFlow.Vortex
