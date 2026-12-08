module
public import DraftFlow.VortexCertificate
public import DraftFlow.VortexReadout

namespace DraftFlow.Vortex
@[expose] public section
open Finset DraftFlow.Spectrum

private theorem wrap_range (x : ℤ) : wrap x<12 := by unfold wrap; omega
private theorem wrap_cast (x : ℤ) : (wrap x:ℤ)=x%12 := by unfold wrap; omega

theorem cell_grid (f : ℕ → ℕ → Moment) (x y : ℤ) :
    cell (grid f) x y = f (wrap x) (wrap y) := by
  have hx := wrap_range x
  have hy := wrap_range y
  have bound : 12*wrap y+wrap x<144 := by omega
  simp [cell,grid,bound,show (12*wrap y+wrap x)%12=wrap x by omega,
    show (12*wrap y+wrap x)/12=wrap y by omega]

def localUpdate (D : ℤ) (neighbors : ℤ → ℤ → Moment) : Moment :=
  velocities.foldl (fun v c =>
    let z := pop D c.1 c.2 (neighbors c.1 c.2)
    ⟨v.rho+z,v.jx+c.1*z,v.jy+c.2*z⟩) ⟨0,0,0⟩

private theorem local_congr (D : ℤ) (f g : ℤ → ℤ → Moment)
    (h : ∀ (i j : ℤ), (-1 : ℤ) ≤ i → i ≤ 1 → (-1 : ℤ) ≤ j → j ≤ 1 → f i j = g i j) :
    localUpdate D f=localUpdate D g := by
  have v : velocities=[(-1,-1),(-1,0),(-1,1),(0,-1),(0,0),(0,1),(1,-1),(1,0),(1,1)] := rfl
  simp only [localUpdate,v,List.foldl_cons,List.foldl_nil]
  simp [h]

theorem cell_step (D : ℤ) (a : Array Moment) (x y : ℤ) :
    cell (step D a) x y = localUpdate D (fun i j => cell a (x-i) (y-j)) := by
  unfold step
  rw [cell_grid]
  change localUpdate D (fun i j => cell a ((wrap x:ℤ)-i) ((wrap y:ℤ)-j)) = _
  apply local_congr D (fun i j => cell a ((wrap x:ℤ)-i) ((wrap y:ℤ)-j)) (fun i j => cell a (x-i) (y-j))
  intro i j _ _ _ _
  unfold cell
  simp only [wrap]
  congr 2; omega

def field (flag : ℤ → ℤ → Bool) (t : ℕ) (x y : ℤ) : Moment :=
  cell (orbit t) (x-(if flag (x/12) (y/12) then 2 else 0)) y

def advance (D : ℤ) (f : ℤ → ℤ → Moment) (x y : ℤ) : Moment :=
  localUpdate D (fun i j => f (x-i) (y-j))

private theorem boundary_at (a : Array Moment) (clear : boundaryClear a=true) (x y : ℤ)
    (edge : x%12=0 ∨ x%12=11 ∨ y%12=0 ∨ y%12=11) (flag : Bool) :
    cell a (x-(if flag then 2 else 0)) y=⟨0,0,0⟩ := by
  have hx := wrap_range x
  have hy := wrap_range y
  let k := 12*wrap y+wrap x
  have ke : k ∈ List.range 144 := List.mem_range.mpr (by dsimp [k]; omega)
  have xk : k%12=wrap x := by dsimp [k]; omega
  have yk : k/12=wrap y := by dsimp [k]; omega
  have E : wrap x=0 ∨ wrap x=11 ∨ wrap y=0 ∨ wrap y=11 := by unfold wrap; omega
  have v := List.all_eq_true.mp clear k ke
  simp only [xk,yk,E,ite_true,decide_eq_true_eq] at v
  have sync (d : ℤ) : cell a (x-d) y=cell a ((wrap x:ℤ)-d) (wrap y) := by
    unfold cell; simp only [wrap]; congr 2; omega
  cases flag
  · simpa using (sync 0).trans (by simpa using v.1)
  · exact (sync 2).trans v.2

/-- Across a tile seam the predecessor is a zero boundary moment for either
vortex position. This permits a fully arbitrary sign pattern on the lattice. -/
theorem tiled_step (flag : ℤ → ℤ → Bool) (t : ℕ) (ht : t≤2) (x y : ℤ) :
    advance (denominator t) (field flag t) x y = field flag (t+1) x y := by
  unfold advance field
  rw [orbit,cell_step]
  apply local_congr
  intro i j il ih jl jh
  have comm (b : Bool) : x-i-(if b then (2:ℤ) else 0)=x-(if b then 2 else 0)-i := by ring
  rw [← comm]
  by_cases eq : (x-i)/12=x/12 ∧ (y-j)/12=y/12
  · rw [eq.1,eq.2]
  · have bd : (x-i)%12=0 ∨ (x-i)%12=11 ∨ (y-j)%12=0 ∨ (y-j)%12=11 := by omega
    rw [boundary_at _ (halo t ht) _ _ bd,boundary_at _ (halo t ht) _ _ bd]

def evolution (flag : ℤ → ℤ → Bool) : ℕ → ℤ → ℤ → Moment
  | 0 => field flag 0
  | t+1 => advance (denominator t) (evolution flag t)

theorem three_steps (flag : ℤ → ℤ → Bool) :
    evolution flag 3 = field flag 3 := by
  have E (t : ℕ) (ht : t≤3) : evolution flag t=field flag t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [evolution,ih (by omega)]
      exact funext fun x => funext fun y => tiled_step flag t (by omega) x y
  exact E 3 le_rfl

end
end DraftFlow.Vortex
