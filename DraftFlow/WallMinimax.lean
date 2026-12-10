module
public import DraftFlow.Laws
public import Mathlib.Data.Fintype.Card

namespace DraftFlow.Coverage
@[expose] public section
open Finset

/-- The public support map assigns each address to at most one strip.
    The two values are the words after quantization. -/
structure WallWords (Site Address Word : Type*) where
  support : Address → Option Site
  resting : Address → Word
  driven : Address → Word

def WallWords.read {Site Address Word : Type*} [DecidableEq Site]
    (wall : WallWords Site Address Word) (mark : Option Site) (address : Address) : Word :=
  if mark.isSome && decide (wall.support address = mark) then
    wall.driven address
  else
    wall.resting address

/-- S5 requires a public witness address with a distinct quantized word
    for every strip whose response exceeds the strict detection threshold. -/
def WallWords.Discernible {Site Address Word : Type*}
    (wall : WallWords Site Address Word) (response : Site → ℝ) (ε : ℝ)
    (witness : Site → Address) : Prop :=
  ∀ j, 2 * ε < response j →
    wall.support (witness j) = some j ∧ wall.driven (witness j) ≠ wall.resting (witness j)

/-- If quantization erases the change at every address of a strip, its
    entire encoded input agrees with the encoded resting wall. -/
theorem erased_strip_reads_as_rest {Site Address Word : Type*} [DecidableEq Site]
    (wall : WallWords Site Address Word) (j : Site)
    (erased : ∀ a, wall.support a = some j → wall.driven a = wall.resting a) :
    wall.read (some j) = wall.read none := by
  funext a
  by_cases h : wall.support a = some j
  · simp [WallWords.read, h, erased a h]
  · simp [WallWords.read, h]

/-- Testing against the resting word at the witness address recovers the
    candidate mark bit with one word read. -/
theorem mark_word_test {Site Address Word : Type*} [DecidableEq Site]
    (wall : WallWords Site Address Word) (response : Site → ℝ) (ε : ℝ)
    (witness : Site → Address) (visible : wall.Discernible response ε witness)
    {j : Site} (hj : 2 * ε < response j) (mark : Option Site) :
    wall.read mark (witness j) ≠ wall.resting (witness j) ↔ mark = some j := by
  obtain ⟨hs, hw⟩ := visible j hj
  cases mark with
  | none => simp [WallWords.read]
  | some k =>
    by_cases h : k = j
    · subst k
      simp [WallWords.read, hs, hw]
    · simp [WallWords.read, hs, h, Ne.symm h]

/-- A successful estimate for a detectable strip triggers the alarm at ε. -/
theorem detectable_estimate_alarms {estimate response ε : ℝ}
    (gap : 2 * ε < response) (accurate : |estimate - response| ≤ ε) :
    ε < estimate := by
  linarith [(abs_le.mp accurate).1]

/-- S5: on each private tape a miss must give the same decision as on
the resting transcript. The set records all distinct sites read at rest. -/
structure RestTrace (Site : Type*) (Tape : Type*) where
  inspected : Tape → Finset Site
  alarmAtRest : Tape → Bool
  alarmAtMark : Tape → Site → Bool

theorem minimax_upper {Site Tape : Type*} [Fintype Site] [Fintype Tape]
    (P : RestTrace Site Tape) (w : Tape → ℝ) (q : ℕ) (s : ℝ)
    (hw : ∀ r, 0 ≤ w r) (hwn : ∑ r, w r = 1)
    (hbudget : ∀ r, (P.inspected r).card ≤ q) (hq : q ≤ Fintype.card Site)
    (miss : ∀ r j, j ∉ P.inspected r → P.alarmAtMark r j = P.alarmAtRest r)
    (rest : s ≤ ∑ r, if P.alarmAtRest r then 0 else w r)
    (active : ∀ j, s ≤ ∑ r, if P.alarmAtMark r j then w r else 0) :
    (2*(Fintype.card Site:ℝ)-q)*s ≤ Fintype.card Site := by
  classical
  let N : ℝ := Fintype.card Site
  let restMass (r : Tape) : ℝ := if P.alarmAtRest r then 0 else w r
  have d : 0 ≤ N-q := by
    have h : (q:ℝ) ≤ N := by
      change (q:ℝ) ≤ (Fintype.card Site:ℝ)
      exact_mod_cast hq
    linarith
  have point (r : Tape) :
      (N-q)*restMass r ≤ ∑ j : Site, if P.alarmAtMark r j then 0 else w r := by
    have hcard : ((P.inspected r).card : ℝ) ≤ q := by exact_mod_cast hbudget r
    have hc : (((P.inspected r)ᶜ).card : ℝ) = N-(P.inspected r).card := by
      have h := card_add_card_compl (P.inspected r)
      have hh : ((P.inspected r).card : ℝ) + ((P.inspected r)ᶜ).card = N := by
        change _ = (Fintype.card Site:ℝ)
        exact_mod_cast h
      linarith
    have hnonneg : 0 ≤ restMass r := by dsimp [restMass]; split <;> simp [hw]
    calc
      _ ≤ (((P.inspected r)ᶜ).card : ℝ)*restMass r := by
        rw [hc]
        exact mul_le_mul_of_nonneg_right (by linarith) hnonneg
      _ = ∑ j ∈ (P.inspected r)ᶜ, if P.alarmAtMark r j then 0 else w r := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro j hj
        have hmiss : j ∉ P.inspected r := by simpa using hj
        rw [miss r j hmiss]
      _ ≤ _ := sum_le_univ_sum_of_nonneg (fun j => by split <;> simp [hw])
  have upper (j : Site) : (∑ r, if P.alarmAtMark r j then 0 else w r) ≤ 1-s := by
    have h : (∑ r, if P.alarmAtMark r j then 0 else w r) +
        (∑ r, if P.alarmAtMark r j then w r else 0) = 1 := by
      rw [← sum_add_distrib, ← hwn]
      apply sum_congr rfl
      intro r _
      split <;> simp_all
    linarith [active j]
  have h := sum_le_sum (s := (univ : Finset Tape)) (fun r _ => point r)
  rw [← mul_sum, sum_comm] at h
  have hh := sum_le_sum (s := (univ : Finset Site)) (fun j _ => upper j)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hh
  have rr : s ≤ ∑ r, restMass r := rest
  have bound := (mul_le_mul_of_nonneg_left rr d).trans (h.trans hh)
  change (N-q)*s ≤ N*(1-s) at bound
  change (2*N-q)*s ≤ N
  nlinarith only [bound]

/-- The S5 threshold `2/3` requires at least half of the detectable sites. -/
theorem half_budget {N q : ℕ}
    (h : (2*(N:ℝ)-q)*(2/3) ≤ N) : N ≤ 2*q := by
  exact_mod_cast (show (N:ℝ) ≤ 2*(q:ℝ) by linarith)

/-- With no response above the strict threshold, the output ε meets the
tolerance, including at rest and exactly at the threshold. -/
theorem common_estimate {ε f : ℝ} (lo : 0 ≤ f) (hi : f ≤ 2*ε) :
    |ε-f| ≤ ε := by
  rw [abs_le]
  constructor <;> linarith

/-- If the same oracle produces the same output on each tape, two separated
truths cannot both have success 2/3. This also covers any zero-read estimator. -/
theorem indistinguishable_responses {Tape : Type*} [Fintype Tape]
    (w out : Tape → ℝ) (hw : ∀ r, 0 ≤ w r) (hwn : ∑ r, w r = 1)
    (a b ε : ℝ) (gap : 2*ε < |a-b|) :
    ¬ ((2:ℝ)/3 ≤ ∑ r, if |out r-a| ≤ ε then w r else 0) ∨
    ¬ ((2:ℝ)/3 ≤ ∑ r, if |out r-b| ≤ ε then w r else 0) := by
  classical
  have total : (∑ r, if |out r-a| ≤ ε then w r else 0) +
      (∑ r, if |out r-b| ≤ ε then w r else 0) ≤ 1 := by
    rw [← sum_add_distrib, ← hwn]
    apply sum_le_sum
    intro r _
    by_cases ha : |out r-a| ≤ ε <;> by_cases hb : |out r-b| ≤ ε
    · have triangle := abs_sub_le a (out r) b
      rw [abs_sub_comm a (out r)] at triangle
      linarith
    · simp [ha,hb]
    · simp [ha,hb]
    · simpa [ha,hb] using hw r
  by_cases h : (2:ℝ)/3 ≤ ∑ r, if |out r-a| ≤ ε then w r else 0
  · exact Or.inr fun hh => by linarith
  · exact Or.inl h

/-- A uniform q-subset hits each active site with probability h=q/N.
Balancing the two decision errors gives the matching upper strategy. -/
theorem balanced_decision (h : ℝ) (_h0 : 0 ≤ h) (h1 : h ≤ 1) :
    let b := (1-h)/(2-h)
    0 ≤ b ∧ b ≤ 1 ∧ 1-b = 1/(2-h) ∧ h+(1-h)*b = 1/(2-h) := by
  dsimp
  have hp : 0 < 2-h := by linarith
  refine ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith), ?_, ?_⟩
  · field_simp [hp.ne']
    ring
  · field_simp [hp.ne']
    ring

/-- Exact ideal S5 four-site decision after computing the marked zero-bin
probability as `(1-2/4)^2`. -/
theorem four_site_balance :
    (4:ℝ)/(2*4-1) = 4/7 ∧ (4:ℝ)/(2*4-2) = 2/3 ∧
    (1:ℝ)-1/5 = 4/5 ∧ 1-(1-(1:ℝ)/5)*(1-2/4)^2 = 4/5 ∧
    ∀ b : ℝ, min (1-b) (1-(1-b)*(1-2/4)^2) ≤ 4/5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro b
  by_cases hb : (1:ℝ)/5 ≤ b
  · exact (min_le_left _ _).trans (by linarith)
  · apply (min_le_right _ _).trans
    norm_num at *
    linarith

end
end DraftFlow.Coverage
