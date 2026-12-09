module
public import DraftFlow.Tiles
namespace DraftFlow.Vortex
@[expose] public section
open Finset DraftFlow.Spectrum

noncomputable def beta : ℝ :=
  ((energy (orbit 3):ℝ)+overlap (orbit 3))/(2*energy (orbit 3))

theorem beta_eq : beta =
    (6146019865043809249907125878374177:ℝ)/13893279381272928273932794406092816 := by
  obtain ⟨ep,_,eqn,_⟩ := calibration
  have pos : (0:ℝ)<energy (orbit 3) := by exact_mod_cast ep
  have e : ((energy (orbit 3):ℝ)+overlap (orbit 3))*13893279381272928273932794406092816 =
    (2*energy (orbit 3):ℝ)*6146019865043809249907125878374177 := by exact_mod_cast eqn
  unfold beta
  apply (div_eq_div_iff (by positivity) (by norm_num)).2
  linarith

private theorem sign_cases (n : ℕ) (y v : Word n) : character n y v=1 ∨ character n y v= -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    obtain ⟨b,y⟩ := y
    obtain ⟨c,v⟩ := v
    cases b <;> cases c <;> rcases ih y v with h|h <;> norm_num [character,h]

private theorem tile_dot (s t : ℝ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) :
    (gram (orbit 3) (decide (s<0)) (decide (t<0)):ℝ)/energy (orbit 3) = beta+(1-beta)*(s*t) := by
  obtain ⟨ep,_,_,_,_,e0,e1,k1,k0⟩ := calibration
  have pos : (0:ℝ)<energy (orbit 3) := by exact_mod_cast ep
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  all_goals norm_num [e0,e1,k0,k1,beta,pos.ne']
  all_goals field_simp
  all_goals ring

private theorem average_const (n : ℕ) (c : ℝ) : average n (fun _ => c)=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [average,ih]; ring

/-- The actual inner products of all 144 density pixels in the two cells
enter the detector; their integer scaling cancels in the energy normalization. -/
noncomputable def physicalCorrelation {m : ℕ} (n Q : ℕ) (a : (ZMod m)ˣ) (d : ℕ) :=
  (∑ x ∈ range Q, average n (fun y =>
    let f := fun j : ℕ => decide (character n y (code n (a^j))<0)
    (gram (orbit 3) (f x) (f (if x+d<Q then x+d else x+d-Q)):ℝ)/energy (orbit 3))) / Q

theorem physical_eq {m : ℕ} (n Q : ℕ) (qp : 0<Q) (a : (ZMod m)ˣ) (d : ℕ) :
    physicalCorrelation n Q a d=correlation n Q a beta d := by
  classical
  unfold physicalCorrelation correlation
  simp_rw [tile_dot _ _ (sign_cases ..) (sign_cases ..)]
  simp only [average_add,average_const,average_scale,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  field_simp

theorem physical_first_spacing {m : ℕ} [NeZero m] (n Q : ℕ) (a : (ZMod m)ˣ) (hm : m≤2^n)
    (hq : 0<Q) (large : 12*m≤Q) (obs : ℕ → ℝ)
    (err : ∀ d<m, |obs d-physicalCorrelation n Q a d|≤1/5) (m1 : 1<m) :
    IsLeast {d : ℕ | 0<d ∧ d<m ∧ 3/4<obs d} (orderOf a) ∧
      (12*orderOf a)/12=orderOf a := by
  apply first_spacing n Q a hm hq large beta (by rw [beta_eq]; norm_num)
    (by rw [beta_eq]; norm_num) obs _ m1
  simpa only [physical_eq n Q hq] using err

end
end DraftFlow.Vortex
