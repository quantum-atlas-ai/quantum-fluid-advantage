module
public import DraftFlow.Lattice
public import DraftFlow.Amplification
public import DraftFlow.Reduction
namespace DraftFlow.Vortex
@[expose] public section
open Finset

def validSpacing (m : ℕ) (obs : ℕ → ℝ) (output : ℕ) : Prop :=
  ∃ d, IsLeast {k : ℕ | 0<k ∧ k<m ∧ 3/4<obs k} d ∧ output=12*d

/-- The externally visible classical outputs of the D2Q9 task and order finding
are related by multiplication by twelve in both directions for every instance. -/
theorem spacing_iff {m : ℕ} [NeZero m] (n Q : ℕ) (a : (ZMod m)ˣ) (hm : m≤2^n)
    (hq : 0<Q) (large : 12*m≤Q) (m1 : 1<m) (obs : ℕ → ℝ)
    (err : ∀ d<m, |obs d-measured n Q a d|≤1/5) (output : ℕ) :
    validSpacing m obs output ↔ output=12*orderOf a := by
  have least := (lattice_first_return n Q a hm hq large obs err m1).1
  constructor
  · rintro ⟨d,h,eqn⟩
    rw [eqn,h.unique least]
  · intro h
    exact ⟨_,least,h⟩

/-- An arbitrary randomized short-output solver gives an order finder on the
identical input and private tape. The only postprocessing is integer division. -/
theorem randomized_spacing_reduction {m : ℕ} [NeZero m] (n Q : ℕ) (a : (ZMod m)ˣ)
    (hm : m≤2^n) (hq : 0<Q) (large : 12*m≤Q) (m1 : 1<m)
    {R : Type*} [Fintype R] (w : R → ℝ) (positive : ∀ i,0≤w i) (output : R → ℕ)
    [DecidablePred (fun i => validSpacing m (measured n Q a) (output i))]
    (success : 2/3≤∑ i,if validSpacing m (measured n Q a) (output i) then w i else 0) :
    2/3≤∑ i,if output i/12=orderOf a then w i else 0 := by
  apply DraftFlow.transfer_randomized w positive _ _ _ success
  intro i h
  have eqn := (spacing_iff n Q a hm hq large m1 _ (fun _ _ => by norm_num) _).1 h
  rw [eqn]; omega

end
end DraftFlow.Vortex
