module

public import QuantumFluidAdvantage.DelayedLatticeMemory.Dynamics
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!

# Phase preparation and the square-root classical sketch

The stream contains exactly one word per basis address. A word acts diagonally
on the retained register. The classical sketch records two lines of signs with
a shared random origin; choosing that origin uniformly gives the site law.
-/

namespace QuantumFluidAdvantage.DelayedLatticeMemory
@[expose] public section
open Finset
variable {N : ℕ} [NeZero N]

/-- The real amplitude multiplier at basis address j when word i arrives. -/
def mark {A : Type} [DecidableEq A] (i : A) (word : Bool) (j : A) : ℝ :=
  if i = j then sign word else 1

/-- On every basis address, the sequential diagonal phase gates write exactly its own sign. -/
theorem phase_load {A : Type} [Fintype A] [DecidableEq A] (words : A → Bool) (j : A) :
    ∏ i : A, mark i (words i) j = sign (words j) := by
  simp [mark]

/-- Read each of the two actual population words at its designated basis address. -/
def wordAt (a b : ZMod N → Bool) (j : ZMod N × Bool) : Bool :=
  if j.2 then b j.1 else a j.1

/-- Amplitudes after loading both channels, in units of the uniform input amplitude. -/
noncomputable def loaded (a b : ZMod N → Bool) : Field N := fun x =>
  (∏ i, mark i (wordAt a b i) (x,false), ∏ i, mark i (wordAt a b i) (x,true))

/-- Opposite post-stream shifts on the direction and address register. -/
def shift (z : Field N) (t : ℕ) : Field N := fun x => ((z (x-t)).1, (z (x+t)).2)

/-- The same phase register, delayed shift and two-mode Born readout produce the ideal law. -/
theorem quantum_readout (a b : ZMod N → Bool) (t : ℕ) :
    law (shift (loaded a b) t) = ideal a b t := by
  have H : shift (loaded a b) t = ballistic a b t := by
    funext x; simp [shift,loaded,phase_load,wordAt,ballistic]
  rw [H,ballistic_law]

/-- Address and direction occupy exactly a space of dimension 2N. -/
theorem register_dimension : Fintype.card (ZMod N × Bool) = 2*N := by
  simp [ZMod.card,Nat.mul_comm]

/-- Internal state after a classical pass: an origin, a short left row and a strided right row. -/
structure Sketch (N m : ℕ) where
  origin : ZMod N
  left : Fin m → Bool
  right : Fin m → Bool

/-- State retained from the stream for one choice of origin. -/
def save {m : ℕ} (u : ZMod N) (a b : ZMod N → Bool) : Sketch N m :=
  ⟨u, fun r => a (u-r.val), fun j => b (u+(j.val*m : ℕ))⟩

omit [NeZero N] in
/-- The offset 2t is decomposed as qm+r; the stored signs meet exactly at the returned site. -/
theorem sketch_parity {m t : ℕ} (hm : 0 < m) (ht : 2*t < m*m)
    (u : ZMod N) (a b : ZMod N → Bool) :
    let r : Fin m := ⟨(2*t)%m, Nat.mod_lt _ hm⟩
    let j : Fin m := ⟨(2*t)/m, (Nat.div_lt_iff_lt_mul hm).mpr ht⟩
    let s := save (m := m) u a b
    xor (s.left r) (s.right j) = parity a b t (u-(r.val:ZMod N)+t) := by
  dsimp [save,parity]
  have E : (((2*t)/m*m : ℕ) : ZMod N) + (((2*t)%m : ℕ) : ZMod N) = 2*(t:ZMod N) := by
    have H := Nat.mod_add_div (2*t) m
    rw [Nat.mul_comm m, Nat.add_comm] at H
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ZMod N) H
  congr 1
  · congr 1; abel
  · congr 1; linear_combination E

omit [NeZero N] in
/-- For any fixed delayed time the reported site is a translation of the uniform origin. -/
theorem sketch_site_bijective (m t : ℕ) :
    Function.Bijective (fun u : ZMod N => u-(((2*t)%m:ℕ):ZMod N)+t) := by
  exact (Equiv.addRight _).bijective.comp (Equiv.subRight _).bijective

/-- Under any stream order that visits every address once, the product of the actual
per-word phase multipliers on one amplitude is its signed input value. -/
theorem sequential_load {A : Type} [Fintype A] [DecidableEq A] (words : A → Bool)
    (order : List A) (once : order.Nodup) (allWords : order.toFinset = univ) (j : A) :
    (order.map (fun i => mark i (words i) j)).prod = sign (words j) := by
  rw [← List.prod_toFinset _ once, allWords, phase_load]

/-- A grid with 2^n sites needs n+1 qubits for the phase register. -/
theorem phase_qubits (n : ℕ) (hN : N = 2^n) :
    Fintype.card (ZMod N × Bool) = 2^(n+1) := by
  rw [register_dimension,hN,pow_succ,Nat.mul_comm]

/-- Decode the classical sketch using only the retained state and delayed time. -/
def readSketch {m : ℕ} (s : Sketch N m) (hm : 0 < m) (t : ℕ) (ht : 2*t < m*m) :
    ZMod N × Bool :=
  let r : Fin m := ⟨(2*t)%m, Nat.mod_lt _ hm⟩
  let j : Fin m := ⟨(2*t)/m, (Nat.div_lt_iff_lt_mul hm).mpr ht⟩
  (s.origin-(r.val:ZMod N)+t, xor (s.left r) (s.right j))

/-- With a uniformly chosen origin the actual decoder has the ideal distribution at every site
and label. This counts all origins and includes the null outcome. -/
theorem sketch_law {m : ℕ} (hm : 0 < m) (t : ℕ) (ht : 2*t < m*m) (a b : ZMod N → Bool)
    (o : Output N) :
    (∑ u : ZMod N, if some (readSketch (save (m := m) u a b) hm t ht) = o
      then 1/(N:ℝ) else 0) = ideal a b t o := by
  let loc (u : ZMod N) := u-(((2*t)%m:ℕ):ZMod N)+t
  have R (u : ZMod N) : readSketch (save (m := m) u a b) hm t ht =
      (loc u, parity a b t (loc u)) := Prod.ext rfl (sketch_parity hm ht u a b)
  let f (i : ZMod N) := if some (i, parity a b t i) = o then 1/(N:ℝ) else 0
  simp_rw [R]
  change (∑ u, f (loc u)) = _
  rw [(sketch_site_bijective m t).sum_comp f]
  rcases o with _ | ⟨x,c⟩
  · simp [f,ideal]
  · simp only [f, Option.some.injEq, Prod.mk.injEq, ideal]
    rw [show (∑ i : ZMod N, if i = x ∧ parity a b t i = c then 1/(N:ℝ) else 0) =
        ∑ i : ZMod N, if i = x then (if parity a b t i = c then 1/(N:ℝ) else 0) else 0 by
          apply sum_congr rfl; intro i _; by_cases hi : i = x <;> simp [hi]]
    simp [eq_comm]

/-- One public-address input word updates exactly the classical slots assigned to that address. -/
def retainWord {A I : Type} [DecidableEq A] (addr : I → A) (slots : I → Bool)
    (letter : A × Bool) : I → Bool := fun i => if addr i = letter.1 then letter.2 else slots i

/-- An actual left-to-right fold over the input stream recovers every requested retained slot. -/
theorem retain_stream {A I : Type} [DecidableEq A] (addr : I → A) (words : A → Bool)
    (order : List A) (slots : I → Bool) (i : I) :
    (order.map (fun j => (j,words j))).foldl (retainWord addr) slots i =
      if addr i ∈ order then words (addr i) else slots i := by
  induction order generalizing slots with
  | nil => simp
  | cons j order ih =>
    simp only [List.map_cons,List.foldl_cons,ih,List.mem_cons]
    by_cases h : addr i = j <;> by_cases hm : addr i ∈ order <;> simp [retainWord,h,hm]

omit [NeZero N] in
/-- The two retained rows at end of input are realized by a single pass on the same direction-address
stream as the quantum phase register, with no random access to previous letters. -/
theorem save_stream {m : ℕ} (u : ZMod N) (a b : ZMod N → Bool)
    (order : List (ZMod N × Bool)) (cover : ∀ j, j ∈ order) :
    let stream := order.map (fun j => (j,wordAt a b j))
    let s := save (m := m) u a b
    stream.foldl (retainWord (fun r : Fin m => (u-r.val,false))) (fun _ => false) = s.left ∧
    stream.foldl (retainWord (fun j : Fin m => (u+(j.val*m : ℕ),true))) (fun _ => false) = s.right := by
  constructor <;> funext i <;> simp [retain_stream,cover,save,wordAt]

/-- Born probability of the final normalized two-component Hadamard, directly in the
physical units of the observable. -/
theorem hadamard_born (z : Field N) (x : ZMod N) (c : Bool) :
    ((if c then (z x).1-(z x).2 else (z x).1+(z x).2) /
      Real.sqrt (2*N) / Real.sqrt 2)^2 = law z (some (x,c)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*N)]
  cases c <;> simp only [law,weight,Bool.false_eq_true, ↓reduceIte] <;> ring

end
end QuantumFluidAdvantage.DelayedLatticeMemory
