module
public import DraftFlow.Transport
public import DraftFlow.Acoustic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Floor.Semifield
namespace DraftFlow
@[expose] public section

/-- Natural-number division, directly executable on the returned binary words.
p/q is the positive observation already rescaled into reciprocal-order units. -/
def recoverWords (p q : ℕ) := (2*q+p)/(2*p)

theorem recoverWords_eq (p q : ℕ) (hp : 0<p) (hq : 0<q) :
    recoverWords p q = decode ((p:ℝ)/q) := by
  unfold recoverWords decode
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  congr 1
  push_cast
  field_simp

private theorem ord_le {m : ℕ} [NeZero m] (a : (ZMod m)ˣ) : orderOf a ≤ m :=
  orderOf_le_card_univ.trans ((ZMod.card_units_eq_totient m).le.trans (Nat.totient_le m))

/-- Concrete binary postprocessor for the transported receiver. A classical
solver only returns two integers z,q approximating the physical velocity z/q. -/
theorem volume_binary_reduction {m : ℕ} [NeZero m] (a : (ZMod m)ˣ) (n z q : ℕ)
    (hL : 64*m^2≤n+1) (hq : 0<q)
    (err : |(z:ℝ)/q-Transport.reading a n| ≤ 1/(8192*(m:ℝ)^2)) :
    recoverWords (256*z) q = orderOf a := by
  have h := Transport.physical_recovers a n m ((z:ℝ)/q) (orderOf_pos _) (ord_le a) hL err
  have hz : 0<z := by
    by_contra! nh
    have e : z=0 := by omega
    rw [e] at h
    norm_num [decode] at h
    have := orderOf_pos a
    omega
  rw [recoverWords_eq _ _ (by positivity) hq]
  convert h using 2; push_cast; ring

/-- Rational encoding of (1+v/C)/2 as p/q permits signed physical pressure v. -/
theorem pressure_binary_reduction {m : ℕ} [NeZero m] (a : (ZMod m)ˣ) (n p q : ℕ)
    (hL : 64*m^2≤n+1) (hp : 0<p) (hq : 0<q) (h v : ℝ) (hh : 0<h)
    (f : ℕ → Bool) (representation : (p:ℝ)/q=(1+v/(-h^2/2))/2)
    (err : |v-mixed a n h f| ≤ (h^2/2)/(16*(m:ℝ)^2)) :
    recoverWords p q = orderOf a := by
  rw [recoverWords_eq _ _ hp hq,representation]
  exact mixed_recovers a n m h v f hh (orderOf_pos a) (ord_le a) hL err

/-- Pointwise reductions preserve success mass for any finite private random tape. -/
theorem transfer_randomized {R : Type*} [Fintype R] (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (good exactOrder : R → Prop) [DecidablePred good] [DecidablePred exactOrder]
    (correct : ∀ r, good r → exactOrder r)
    (success : 2/3 ≤ ∑ r, if good r then w r else 0) :
    2/3 ≤ ∑ r, if exactOrder r then w r else 0 := by
  apply success.trans
  apply Finset.sum_le_sum
  intro r _
  by_cases h : good r
  · simp [h,correct r h]
  · by_cases g : exactOrder r <;> simp [h,g,hw]

end
end DraftFlow
