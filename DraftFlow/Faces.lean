module
public import DraftFlow.Modes
namespace DraftFlow.Shear
@[expose] public section
open Finset Real

/-- Gradient on cells of a primitive stored on its H+1 faces. -/
def differences : List ℝ → List ℝ
  | x :: y :: ys => (y-x) :: differences (y::ys)
  | _ => []

noncomputable def facePass (prev x : ℝ) : List ℝ → List ℝ
  | [] => [(2*prev+4*x)/6]
  | y :: ys => (prev+4*x+y)/6 :: facePass x y ys

noncomputable def faceStep : List ℝ → List ℝ
  | x :: y :: ys => facePass y x (y::ys)
  | xs => xs

private theorem pass_diff (prev x y : ℝ) (ys : List ℝ) :
    differences (facePass prev x (y::ys)) =
      sweep (x-prev) (y-x) (differences (y::ys)) := by
  induction ys generalizing prev x y with
  | nil =>
    simp only [facePass,differences,sweep,List.cons.injEq,and_true]
    ring
  | cons z zs ih =>
    change ((x+4*y+z)/6-(prev+4*x+y)/6) :: differences (facePass x y (z::zs)) =
      ((x-prev+4*(y-x)+(z-y))/6) :: sweep (y-x) (z-y) (differences (z::zs))
    rw [ih]
    congr 1
    ring

theorem derivative_commutes (xs : List ℝ) :
    differences (faceStep xs) = step (differences xs) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [faceStep,pass_diff]
      change sweep (x-y) _ _ = sweep (-(y-x)) _ _
      rw [neg_sub]

def Bounded (M : ℝ) (xs : List ℝ) := ∀ z ∈ xs, |z| ≤ M

private theorem blend {M a b c : ℝ} (ha : |a|≤M) (hb : |b|≤M) (hc : |c|≤M) :
    |(a+4*b+c)/6| ≤ M := by
  rw [abs_le] at *
  constructor <;> linarith

private theorem pass_bound (M prev x : ℝ) (xs : List ℝ)
    (hp : |prev|≤M) (hx : |x|≤M) (hxs : Bounded M xs) :
    Bounded M (facePass prev x xs) := by
  induction xs generalizing prev x with
  | nil =>
    intro z hz
    simp only [facePass,List.mem_singleton] at hz
    subst z
    convert blend hp hx hp using 2; ring
  | cons y ys ih =>
    have hy := hxs y (by simp)
    intro z hz
    rw [facePass,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact blend hp hx hy
    · exact ih x y hx hy (fun v hv => hxs v (List.mem_cons_of_mem _ hv)) z hz

theorem face_bound (M : ℝ) (xs : List ℝ) (h : Bounded M xs) : Bounded M (faceStep xs) := by
  cases xs with
  | nil => exact h
  | cons x xs =>
    cases xs with
    | nil => exact h
    | cons y ys =>
      exact pass_bound M y x (y::ys) (h _ (by simp)) (h _ (by simp))
        (fun v hv => h v (List.mem_cons_of_mem _ hv))

noncomputable def faceEvolution (xs : List ℝ) : ℕ → List ℝ
  | 0 => xs
  | t+1 => faceStep (faceEvolution xs t)

theorem evolution_difference (xs : List ℝ) (t : ℕ) :
    differences (faceEvolution xs t) = evolve (differences xs) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [faceEvolution,derivative_commutes,ih,evolve]

private theorem differences_sum (x : ℝ) (xs : List ℝ) :
    (differences (x::xs)).sum = lastCell x xs - x := by
  induction xs generalizing x with
  | nil => simp [differences,lastCell]
  | cons y ys ih =>
    change (y-x)+(differences (y::ys)).sum = lastCell y ys -x
    rw [ih]; ring

private theorem last_mem (x : ℝ) (xs : List ℝ) : lastCell x xs ∈ x::xs := by
  induction xs generalizing x with
  | nil => simp [lastCell]
  | cons y ys ih => exact List.mem_cons_of_mem x (ih y)

private theorem endpoint_bound (xs : List ℝ) {M : ℝ} (hm : 0≤M) (hs : Bounded M xs) :
    |(differences xs).sum| ≤ 2*M := by
  cases xs with
  | nil => simp [differences,hm]
  | cons x xs =>
    rw [differences_sum]
    exact (abs_sub _ _).trans (by linarith [hs _ (last_mem x xs),hs x (by simp)])

theorem propagated_mass_bound (xs : List ℝ) {M : ℝ} (hm : 0≤M) (hs : Bounded M xs) (t : ℕ) :
    |(evolve (differences xs) t).sum| ≤ 2*M := by
  rw [← evolution_difference]
  apply endpoint_bound _ hm
  induction t with
  | zero => exact hs
  | succ t ih => exact face_bound _ _ ih

/-- Uniform in time and grid height. The forcing is the difference of a
bounded face primitive; the physical wall functional is the actual force sum. -/
theorem wall_discrepancy (xs : List ℝ) {M : ℝ} (hm : 0≤M) (hs : Bounded M xs) (t : ℕ) :
    |∑ s ∈ range t, wall (evolve (differences xs) s)| ≤ 4*M := by
  rw [cumulative_impulse]
  exact (abs_sub _ _).trans (by linarith [endpoint_bound xs hm hs,propagated_mass_bound xs hm hs t])

end
end DraftFlow.Shear
