module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Count recovery from a certified wall-flux interval

The short-time model associates equally spaced fluxes to material counts.
This result is the interval-decoding step of that reduction.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumFluidAdvantage.WallFluxQuantumWeightConstruction

/-- A common interval of width at most one quarter of the model spacing identifies
the material count when each actual flux is within one eighth of its model value. -/
public theorem count_identified_by_interval
    (baseline spacing actual₁ actual₂ lower upper : ℝ)
    (count₁ count₂ : ℕ)
    (hspacing : 0 < spacing)
    (h₁ : |actual₁ - (baseline + (count₁ : ℝ) * spacing)| ≤ spacing / 8)
    (h₂ : |actual₂ - (baseline + (count₂ : ℝ) * spacing)| ≤ spacing / 8)
    (hin₁ : lower ≤ actual₁ ∧ actual₁ ≤ upper)
    (hin₂ : lower ≤ actual₂ ∧ actual₂ ≤ upper)
    (hwidth : upper - lower ≤ spacing / 4) :
    count₁ = count₂ := by
  obtain ⟨h₁lo, h₁hi⟩ := abs_le.mp h₁
  obtain ⟨h₂lo, h₂hi⟩ := abs_le.mp h₂
  rcases lt_trichotomy count₁ count₂ with hlt | heq | hgt
  · have hgap : (count₁ : ℝ) + 1 ≤ (count₂ : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hmul := mul_le_mul_of_nonneg_right hgap hspacing.le
    exfalso
    linarith [hin₁.1, hin₂.2]
  · exact heq
  · have hgap : (count₂ : ℝ) + 1 ≤ (count₁ : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hgt
    have hmul := mul_le_mul_of_nonneg_right hgap hspacing.le
    exfalso
    linarith [hin₂.1, hin₁.2]


/-- Positive weights transfer a uniform local response error into an integrated error. -/
private theorem weighted_interval {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) (r : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hxy : ∀ i ∈ s, |x i - y i| ≤ r) :
    |(∑ i ∈ s, w i * x i) - ∑ i ∈ s, w i * y i| ≤ r * ∑ i ∈ s, w i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (hw i hi), mul_comm r]
  exact mul_le_mul_of_nonneg_left (hxy i hi) (hw i hi)

/-- Local linearization and the quadratic remainder jointly bound the fixed-time count error. -/
public theorem wall_fixed_time_linearization {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (j j0 slope localError nonlinearError : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, |x i - slope| ≤ localError)
    (hJ : |j - j0 - ∑ i ∈ s, w i * x i| ≤ nonlinearError) :
    |j - (j0 + slope * ∑ i ∈ s, w i)| ≤
      nonlinearError + localError * ∑ i ∈ s, w i := by
  have hs := weighted_interval s w x (fun _ => slope) localError hw hx
  simp_rw [mul_comm _ slope, ← Finset.mul_sum] at hs
  have he : j - (j0 + slope * ∑ i ∈ s, w i) =
      (j - j0 - ∑ i ∈ s, w i * x i) +
      ((∑ i ∈ s, w i * x i) - slope * ∑ i ∈ s, w i) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hJ hs)

/-- Finite positive spectral mass controls the omitted heat-window contribution. -/
public theorem wall_spectral_tail {ι : Type*} (s : Finset ι) (mass decay : ι → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hm : ∀ i ∈ s, 0 ≤ mass i)
    (hdec : ∀ i ∈ s, decay i ≤ q) (ht : ∑ i ∈ s, mass i ≤ 1) :
    ∑ i ∈ s, mass i * decay i ≤ q := by
  calc
    ∑ i ∈ s, mass i * decay i ≤ ∑ i ∈ s, mass i * q :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hdec i hi) (hm i hi))
    _ = (∑ i ∈ s, mass i) * q := (Finset.sum_mul _ _ _).symm
    _ ≤ q := by simpa using mul_le_mul_of_nonneg_right ht hq

/-- A deterministic algorithm receiving input only through raw reads of material bits. -/
public inductive MaterialReadTree (n : ℕ) (α : Type) where
  | output (value : α)
  | read (cell : Fin n) (onZero onOne : MaterialReadTree n α)

/-- Run the decision tree and return its output and the actual material read sequence.
A read evaluates the oracle once and follows the branch selected by that value. -/
@[expose] public def MaterialReadTree.run {n : ℕ} {α : Type}
    (bits : Fin n → Bool) : MaterialReadTree n α → α × List (Fin n)
  | .output value => (value, [])
  | .read cell onZero onOne =>
    let result := match bits cell with
      | false => onZero.run bits
      | true => onOne.run bits
    (result.1, cell :: result.2)

/-- Material inputs that agree on the actual reads produce the same execution. -/
public theorem run_eq_of_trace_agreement {n : ℕ} {α : Type}
    (tree : MaterialReadTree n α) (bits other : Fin n → Bool)
    (hagree : ∀ i ∈ (tree.run bits).2, bits i = other i) :
    tree.run bits = tree.run other := by
  induction tree with
  | output value => rfl
  | read cell onZero onOne zeroIH oneIH =>
    cases hcell : bits cell
    · have otherCell : other cell = false := by
        rw [← hagree cell (by simp [MaterialReadTree.run, hcell]), hcell]
      have same := zeroIH (fun i hi => hagree i (by
        simp [MaterialReadTree.run, hcell, hi]))
      simp only [MaterialReadTree.run, hcell, otherCell, same]
    · have otherCell : other cell = true := by
        rw [← hagree cell (by simp [MaterialReadTree.run, hcell]), hcell]
      have same := oneIH (fun i hi => hagree i (by
        simp [MaterialReadTree.run, hcell, hi]))
      simp only [MaterialReadTree.run, hcell, otherCell, same]

/-- The number of perturbed cells in the Boolean input for the fixed-time family. -/
@[expose] public def materialCount {n : ℕ} (bits : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => bits i = true).card

/-- Each raw read-tree run must visit every address on the zero input if the
algorithm returns a valid narrow flux interval for the entire Boolean family. -/
public theorem wall_interval_read_lower_bound {n : ℕ}
    (tree : MaterialReadTree n (ℝ × ℝ)) (flux : (Fin n → Bool) → ℝ)
    (baseline spacing : ℝ) (hspacing : 0 < spacing)
    (hmodel : ∀ bits, |flux bits - (baseline + (materialCount bits : ℝ) * spacing)| ≤ spacing / 8)
    (hcorrect : ∀ bits,
      let interval := (tree.run bits).1
      interval.1 ≤ flux bits ∧ flux bits ≤ interval.2 ∧ interval.2 - interval.1 ≤ spacing / 4) :
    n ≤ (tree.run (fun _ => false)).2.length := by
  let zero : Fin n → Bool := fun _ => false
  let reads := (tree.run zero).2
  have seen : ∀ i : Fin n, i ∈ reads := by
    intro i
    by_contra unseen
    let single : Fin n → Bool := fun j => decide (j = i)
    have hagree : ∀ j ∈ reads, zero j = single j := by
      intro j hj
      have hne : j ≠ i := fun h => unseen (h ▸ hj)
      simp [zero, single, hne]
    have outputEq := congrArg Prod.fst (run_eq_of_trace_agreement tree zero single hagree)
    have hz := hcorrect zero
    have hs := hcorrect single
    rw [← outputEq] at hs
    have sameCount := count_identified_by_interval baseline spacing (flux zero) (flux single)
      (tree.run zero).1.1 (tree.run zero).1.2 (materialCount zero) (materialCount single)
      hspacing (hmodel zero) (hmodel single) ⟨hz.1, hz.2.1⟩ ⟨hs.1, hs.2.1⟩ hz.2.2
    have hzero : materialCount zero = 0 := by simp [materialCount, zero]
    have hfilter : (Finset.univ.filter fun j => single j = true) = {i} := by
      ext j
      simp [single]
    have hsingle : materialCount single = 1 := by simp [materialCount, hfilter]
    omega
  have hall : Finset.univ ⊆ reads.toFinset := fun i _ => by simpa using seen i
  have hcard := Finset.card_le_card hall
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.trans (List.toFinset_card_le reads)

/-- Scan the requested cells in order, without precomputing branches. The
accumulated count and charged read sequence come from the same execution. -/
@[expose] public def materialScan {n : ℕ} (bits : Fin n → Bool) :
    List (Fin n) → ℕ → ℕ × List (Fin n)
  | [], total => (total, [])
  | i :: cells, total =>
    let bit := bits i
    let result := materialScan bits cells (total + if bit then 1 else 0)
    (result.1, i :: result.2)

/-- The scan counts true responses, and its read transcript is the requested
sequence including any repeated addresses. -/
public theorem materialScan_eq {n : ℕ} (bits : Fin n → Bool)
    (cells : List (Fin n)) (total : ℕ) :
    materialScan bits cells total = (total + cells.countP bits, cells) := by
  induction cells generalizing total with
  | nil => simp [materialScan]
  | cons i cells ih =>
    cases hi : bits i <;> simp [materialScan, hi, ih, Nat.add_assoc, Nat.add_comm 1]

/-- Scanning all material addresses recovers the Hamming weight and makes
exactly one charged read per cell on every input. -/
public theorem material_full_scan {n : ℕ} (bits : Fin n → Bool) :
    (materialScan bits (List.finRange n) 0).1 = materialCount bits ∧
    (materialScan bits (List.finRange n) 0).2.length = n := by
  rw [materialScan_eq]
  have hcount := (List.nodup_finRange n).card_eq_countP (P := fun i => bits i = true)
  have hbits : (fun i => decide (bits i = true)) = bits := by
    funext i
    cases bits i <;> rfl
  rw [List.toFinset_finRange, hbits] at hcount
  exact ⟨by simpa only [zero_add, materialCount] using hcount.symm, List.length_finRange⟩

end QuantumFluidAdvantage.WallFluxQuantumWeightConstruction
