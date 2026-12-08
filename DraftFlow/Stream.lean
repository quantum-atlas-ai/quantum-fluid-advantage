module
public import QuantumFluidAdvantage.DelayedLatticeMemory.Separation
public import DraftFlow.Scalar
namespace DraftFlow.Stream
@[expose] public section
open QuantumFluidAdvantage.DelayedLatticeMemory

/-- A full binary source tree in stream order. Number leaves from zero left to right. -/
inductive Source
  | word (neg : Bool)
  | branch (left right : Source)

def source (f : ℕ → Bool) (start : ℕ) : ℕ → Source
  | 0 => .word (f start)
  | d+1 => .branch (source f start d) (source f (start+2^d) d)

def chooseBit (addr : ℕ → Bool) (start : ℕ) : Source → Bool
  | .word b => b
  | .branch l r => if addr start then chooseBit addr (start+1) r else chooseBit addr (start+1) l

def offset (addr : ℕ → Bool) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => (if addr start then 2^d else 0) + offset addr (start+1) d

theorem source_index (addr f : ℕ → Bool) (k start d : ℕ) :
    chooseBit addr k (source f start d) = f (start+offset addr k d) := by
  induction d generalizing k start with
  | zero => simp [source, chooseBit, offset]
  | succ d ih => cases h : addr k <;> simp [source, chooseBit, offset, h, ih, Nat.add_assoc]

/-- Basis simulation of a prefixGate Toffoli prefix flag. It must return its
scratch bit cleared; the only retained effect is a Z phase (Boolean parity). -/
def prefixGate (parent agrees : Bool) (child : Bool → Bool) : Bool × Bool :=
  let guard := parent && agrees
  let scratch := false ^^ guard
  (scratch ^^ guard, child scratch)

@[simp] theorem scoped_clean (a b : Bool) (child : Bool → Bool) :
    prefixGate a b child = (false, child (a && b)) := by cases a <;> cases b <;> rfl

def phase (addr : ℕ → Bool) (k : ℕ) (enabled : Bool) : Source → Bool
  | .word b => enabled && b
  | .branch l r =>
    (prefixGate enabled (!(addr k)) (fun e => phase addr (k+1) e l)).2 ^^
    (prefixGate enabled (addr k) (fun e => phase addr (k+1) e r)).2

theorem phase_correct (s : Source) (addr : ℕ → Bool) (k : ℕ) (e : Bool) :
    phase addr k e s = (e && chooseBit addr k s) := by
  induction s generalizing k e with
  | word => rfl
  | branch l r hl hr =>
    cases e <;> cases h : addr k <;> simp [phase, scoped_clean, chooseBit, hl, hr, h]

theorem sequential_basis_phase (addr f : ℕ → Bool) (d : ℕ) :
    phase addr 0 true (source f 0 d) = f (offset addr 0 d) := by
  simp [phase_correct, source_index]

/-- A negative control may cost two X gates. Eight per branch covers traversal
of both edges, computation and uncomputation, including these X gates. -/
def gateBound : Source → ℕ
  | .word b => if b then 1 else 0
  | .branch l r => gateBound l + gateBound r + 8

theorem linear_loader (f : ℕ → Bool) (start d : ℕ) :
    gateBound (source f start d) + 8 ≤ 9*2^d := by
  induction d generalizing start with
  | zero => cases h : f start <;> simp [source,gateBound,h]
  | succ d ih =>
    simp only [source,gateBound,pow_succ]
    have a := ih start
    have b := ih (start+2^d)
    omega

/-- Actual upstream Born law compared to the *positive-collision* physical law,
together with the serialized one-way link lower bound. -/
theorem link_separation {N : ℕ} [NeZero N] {R M : Type} [Fintype R] [Fintype M]
    (k s τ : ℕ) (hk : 0<k) (hN : N=64*k^2)
    (P : Protocol N R M) (w : R → ℝ) (hw : ∀ r, 0≤w r) (h1 : ∑ r, w r=1)
    (accurate : Accurate P w) (cap : Fintype.card M ≤ 2^s) :
    (∀ x : Bits (ZMod N), ∀ t : Time N,
      WithinTV (law (evolve (1/(100*N)) (initial x.1 x.2) t.val))
        (law (shift (loaded x.1 x.2) t.val)) (1/32)) ∧
      Fintype.card (ZMod N × Bool) = 2*N ∧ τ*k ≤ τ*s := by
  obtain ⟨h,dim,lower⟩ := delayed_memory_separation k s hk hN P w hw h1 accurate cap
  exact ⟨h,dim,Nat.mul_le_mul_left τ lower⟩

/-- A closed finite separation at a concrete dyadic width under the one-way service tariff.
Compare retained register plus 9 gates per leaf, separately from local readout. -/
theorem link_witness {R M : Type} [Fintype R] [Fintype M] (s : ℕ)
    (P : Protocol (64*1024^2) R M) (w : R → ℝ) (hw : ∀ r, 0≤w r)
    (h1 : ∑ r, w r=1) (acc : Accurate P w) (cap : Fintype.card M ≤ 2^s)
    (f : ℕ → Bool) :
    gateBound (source f 0 27) + (64*1024^2)*27 < (64*1024^2)*s := by
  have low := (link_separation 1024 s 1 (by decide) rfl P w hw h1 acc cap).2.2
  have gates := linear_loader f 0 27
  norm_num at low gates ⊢
  omega

/-- The link advantage factor is unbounded. At scale n the split bound is at
least n+1, even allowing N additional local gates in the quantum budget. -/
theorem growing_link_gap (n : ℕ) {N s : ℕ} [NeZero N]
    (hN : N = 64*(2^(n+10))^2)
    {R M : Type} [Fintype R] [Fintype M] (P : Protocol N R M)
    (w : R → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (acc : Accurate P w) (cap : Fintype.card M ≤ 2^s) (f : ℕ → Bool) :
    let d := 2*n+27
    (∀ a b : ZMod N → Bool, ∀ t : Time N,
      WithinTV (law (shift (loaded a b) t.val))
        (law (evolve (1/(100*N)) (initial a b) t.val)) (1/32)) ∧
    Fintype.card (ZMod N × Bool) = 2^d ∧
    (n+1)*(gateBound (source f 0 d) + N + N*d) ≤ N*s := by
  dsimp
  have low := (delayed_memory_separation (2^(n+10)) s (by positivity) hN P w hw hw1 acc cap).2.2
  have dim : 2^(2*n+27) = 2*N := by
    rw [hN, show 2*n+27 = (n+10)*2+7 by omega, pow_add, pow_mul]; ring
  have hgate := linear_loader f 0 (2*n+27)
  rw [dim] at hgate
  have small (k : ℕ) : (k+1)*(2*k+46) ≤ 2^(k+10) := by
    have strong (i : ℕ) : (i+4)*(2*i+46) ≤ 2^(i+10) := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [show i+1+10=(i+10)+1 by omega, pow_succ]
        nlinarith
    nlinarith [strong k]
  refine ⟨fun a b t => quantum_accurate a b t, register_dimension.trans dim.symm, ?_⟩
  calc
    _ ≤ (n+1)*(18*N+N+N*(2*n+27)) := by gcongr; omega
    _ = N*((n+1)*(2*n+46)) := by ring
    _ ≤ N*s := Nat.mul_le_mul_left _ ((small n).trans low)

/-- Converting the rigorous velocity error on each arm into a correlation error. -/
theorem cross_error {x y a b e : ℝ} (hx : |x| ≤ 1) (hb : |b| ≤ 1)
    (hxa : |x-a| ≤ e) (hyb : |y-b| ≤ e) : |x*y-a*b| ≤ 2*e := by
  have id : x*y-a*b=x*(y-b)+(x-a)*b := by ring
  rw [id]
  calc
    _ ≤ |x*(y-b)|+|(x-a)*b| := abs_add_le .. 
    _ ≤ 1*e+e*1 := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hx hyb (abs_nonneg _) zero_le_one)
        (mul_le_mul hxa hb (abs_nonneg _) (le_trans (abs_nonneg _) hxa))
    _ = _ := by ring

end
end DraftFlow.Stream
