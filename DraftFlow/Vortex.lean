module
public import DraftFlow.Period
public import Mathlib.Tactic.NormNum
namespace DraftFlow.Vortex
@[expose] public section

structure Moment where
  rho : ℤ
  jx : ℤ
  jy : ℤ
  deriving DecidableEq, Inhabited

def grid (f : ℕ → ℕ → Moment) : Array Moment :=
  ((List.range 144).map (fun k => f (k%12) (k/12))).toArray

def initial : Array Moment := grid fun x y =>
  if x=4 && y=5 then ⟨0,1,0⟩ else if x=4 && y=7 then ⟨0,-1,0⟩
  else if x=3 && y=6 then ⟨0,0,-1⟩ else if x=5 && y=6 then ⟨0,0,1⟩
  else ⟨0,0,0⟩

def wrap (x : ℤ) : ℕ := (x % 12).toNat

def cell (a : Array Moment) (x y : ℤ) := a[12*wrap y+wrap x]?.getD default

def weight (c : ℤ) : ℤ := if c=0 then 4 else 1

def pop (D cx cy : ℤ) (v : Moment) : ℤ :=
  let dot := cx*v.jx+cy*v.jy
  weight cx * weight cy *
    (2*D*(v.rho+3*dot)+9*dot^2-3*(v.jx^2+v.jy^2))

/-- The integer update implements the nonlinear polynomial collision exactly.
All moments of the input have common denominator D. -/
theorem collision_formula (D cx cy : ℤ) (v : Moment) (hp : (D:ℝ)≠0) :
    (pop D cx cy v:ℝ)/(72*(D:ℝ)^2) =
    (weight cx:ℝ)*weight cy/36 *
      ((v.rho:ℝ)/D+3*((cx:ℝ)*(v.jx/D)+(cy:ℝ)*(v.jy/D))+
      (9*((cx:ℝ)*(v.jx/D)+(cy:ℝ)*(v.jy/D))^2-
      3*((v.jx/D:ℝ)^2+(v.jy/D:ℝ)^2))/2) := by
  unfold pop
  push_cast
  field_simp
  ring

def velocities : List (ℤ × ℤ) :=
  [-1,0,1].flatMap fun x => [-1,0,1].map fun y => (x,y)

def step (D : ℤ) (a : Array Moment) : Array Moment := grid fun x y =>
  velocities.foldl (fun v c =>
    let z := pop D c.1 c.2 (cell a ((x:ℤ)-c.1) ((y:ℤ)-c.2))
    ⟨v.rho+z,v.jx+c.1*z,v.jy+c.2*z⟩) ⟨0,0,0⟩

def denominator : ℕ → ℤ
  | 0 => 32
  | t+1 => 72*(denominator t)^2

def orbit : ℕ → Array Moment
  | 0 => initial
  | t+1 => step (denominator t) (orbit t)

def energy (a : Array Moment) : ℤ := a.foldl (fun e v => e+v.rho^2) 0

def overlap (a : Array Moment) : ℤ := (List.range 144).foldl (fun s (k : ℕ) =>
  s + (cell a (k%12) (k/12)).rho * (cell a (((k%12:ℕ):ℤ)-2) (k/12)).rho) 0

end
end DraftFlow.Vortex
