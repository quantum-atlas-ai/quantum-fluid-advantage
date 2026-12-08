module
public import DraftFlow.PhysicalSpacing
namespace DraftFlow.Vortex
@[expose] public section
open Finset DraftFlow.Spectrum

def row : (n : ℕ) → Word n → ℕ
  | 0,_ => 0
  | n+1,(b,y) => 2*row n y+(if b then 1 else 0)

theorem row_bits (n : ℕ) (y : Word n) : bits n (row n y)=y ∧ row n y<2^n := by
  induction n with
  | zero => cases y; exact ⟨rfl, by decide⟩
  | succ n ih =>
    obtain ⟨b,y⟩ := y
    obtain ⟨e,l⟩ := ih y
    have pair (c : ℕ) (hc : c<2) : (2*row n y+c)%2=c ∧ (2*row n y+c)/2=row n y := by omega
    cases b <;> simp only [bits,row,Bool.false_eq_true,ite_false,ite_true,pow_succ]
    · rw [(pair 0 (by decide)).1,(pair 0 (by decide)).2,e]
      exact ⟨rfl,by omega⟩
    · rw [(pair 1 (by decide)).1,(pair 1 (by decide)).2,e]
      exact ⟨rfl,by omega⟩

noncomputable def flags {m : ℕ} (n Q : ℕ) (a : (ZMod m)ˣ) (x y : ℤ) :=
  decide (character n (bits n ((y%(2^n:ℕ)).toNat)) (code n (a^((x%Q).toNat)))<0)

private theorem pixel (flag : ℤ → ℤ → Bool) (x y : ℕ) (k : ℕ) (hk : k<144) :
    evolution flag 3 (12*(x:ℤ)+(k%12:ℕ)) (12*(y:ℤ)+(k/12:ℕ)) =
    cell (orbit 3) (((k%12:ℕ):ℤ)-(if flag x y then 2 else 0)) (k/12:ℕ) := by
  have X : (12*(x:ℤ)+(k%12:ℕ))/12=x := by omega
  have Y : (12*(y:ℤ)+(k/12:ℕ))/12=y := by omega
  rw [three_steps,field,X,Y]
  unfold cell wrap
  congr 2; omega

/-- Directly read the raw terminal density pixels at physical separation 12d. -/
def measuredGram (flag : ℤ → ℤ → Bool) (x y d : ℕ) :=
  (List.range 144).foldl (fun (z : ℤ) (k : ℕ) =>
    z+(evolution flag 3 (12*(x:ℤ)+(k%12:ℕ)) (12*(y:ℤ)+(k/12:ℕ))).rho*
      (evolution flag 3 (12*((x+d:ℕ):ℤ)+(k%12:ℕ)) (12*(y:ℤ)+(k/12:ℕ))).rho) 0

private theorem folding (s : List ℕ) (f g : ℕ → ℤ) (agree : ∀ k∈s,f k=g k) (z : ℤ) :
    s.foldl (fun u k => u+f k) z=s.foldl (fun u k => u+g k) z := by
  induction s generalizing z with
  | nil => rfl
  | cons a s ih =>
    simp only [List.foldl_cons]
    rw [agree a (by simp)]
    exact ih (fun k hk => agree k (by simp [hk])) _

theorem measured_gram (flag : ℤ → ℤ → Bool) (x y d : ℕ) :
    measuredGram flag x y d=gram (orbit 3) (flag x y) (flag (x+d:ℕ) y) := by
  apply folding
  intro k hk
  rw [pixel _ _ _ _ (List.mem_range.mp hk),pixel _ _ _ _ (List.mem_range.mp hk)]

noncomputable def measured {m : ℕ} (n Q : ℕ) (a : (ZMod m)ˣ) (d : ℕ) :=
  (∑ x ∈ range Q, average n (fun y =>
    (measuredGram (flags n Q a) x (row n y) d:ℝ)/energy (orbit 3)))/Q

theorem measured_eq {m : ℕ} (n Q : ℕ) (a : (ZMod m)ˣ) (d : ℕ) (hd : d≤Q) :
    measured n Q a d=physicalCorrelation n Q a d := by
  unfold measured physicalCorrelation
  apply congrArg (fun z : ℝ => z/Q)
  apply sum_congr rfl
  intro x hx
  have xl := mem_range.mp hx
  apply congrArg (average n)
  funext y
  rw [measured_gram]
  have rem : (x+d)%Q=(if x+d<Q then x+d else x+d-Q) := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have h := row_bits n y
  simp only [flags,← Int.natCast_mod,Int.toNat_natCast, Nat.mod_eq_of_lt xl,
    Nat.mod_eq_of_lt h.2,h.1,rem]

/-- End-to-end classical output reduction for the actual third-step pixel field.
The caller may return any admissible measured correlations. -/
theorem lattice_first_return {m : ℕ} [NeZero m] (n Q : ℕ) (a : (ZMod m)ˣ) (hm : m≤2^n)
    (hq : 0<Q) (large : 12*m≤Q) (obs : ℕ → ℝ)
    (err : ∀ d<m, |obs d-measured n Q a d|≤1/5) (m1 : 1<m) :
    IsLeast {d : ℕ | 0<d ∧ d<m ∧ 3/4<obs d} (orderOf a) ∧ (12*orderOf a)/12=orderOf a := by
  apply physical_first_spacing n Q a hm hq large obs _ m1
  intro d hd
  rw [← measured_eq n Q a d (by omega)]
  exact err d hd

end
end DraftFlow.Vortex
