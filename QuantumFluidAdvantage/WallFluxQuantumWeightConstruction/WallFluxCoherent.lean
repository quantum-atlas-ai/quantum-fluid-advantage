module

public import QuantumFluidAdvantage.WallFluxQuantumWeightConstruction.WallFluxQuery

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Coherent raw material queries

The address register controls the permutation implementing a material read.
The other registers, including a realification register for complex amplitudes,
form the finite workspace. Shared gates act independently of the material.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Finset

namespace QuantumFluidAdvantage.WallFluxQuantumWeightConstruction

/-- A real amplitude table with an address register and a finite workspace. -/
public abbrev Amplitudes (n : ℕ) (W : Type*) := Fin n → W → ℝ

/-- The squared norm in one address fibre. -/
@[expose] public noncomputable def addressMass {n : ℕ} {W : Type*} [Fintype W]
    (s : Amplitudes n W) (i : Fin n) : ℝ := ∑ z : W, (s i z)^2

/-- Total squared norm of the amplitude table. -/
@[expose] public noncomputable def stateMass {n : ℕ} {W : Type*} [Fintype W]
    (s : Amplitudes n W) : ℝ := ∑ i : Fin n, addressMass s i

/-- The squared distance restricted to one address fibre. -/
@[expose] public noncomputable def addressDistance {n : ℕ} {W : Type*} [Fintype W]
    (s t : Amplitudes n W) (i : Fin n) : ℝ := ∑ z : W, (s i z - t i z)^2

/-- Squared distance between two complete amplitude tables. -/
@[expose] public noncomputable def stateDistance {n : ℕ} {W : Type*} [Fintype W]
    (s t : Amplitudes n W) : ℝ := ∑ i : Fin n, addressDistance s t i

/-- Fixed gates, including the realifications of unitary gates, preserve squared
norm and distance. The operation is called on the state during execution. -/
public structure SharedGate (n : ℕ) (W : Type*) [Fintype W] where
  act : Amplitudes n W → Amplitudes n W
  preservesMass : ∀ s, stateMass (act s) = stateMass s
  preservesDistance : ∀ s t, stateDistance (act s) (act t) = stateDistance s t

/-- An explicit tape of shared gates and raw reads. Each read consists of
one workspace permutation per address and material-bit value. -/
public inductive CoherentOperation (n : ℕ) (W : Type*) [Fintype W] where
  | gate (g : SharedGate n W)
  | read (oracle : Fin n → Bool → W ≃ W)

/-- Apply the chosen shared gate or the inverse-index pullback of the addressed
permutation. In particular the read acts on every input amplitude coherently. -/
@[expose] public noncomputable def CoherentOperation.step {n : ℕ} {W : Type*} [Fintype W]
    (bits : Fin n → Bool) (s : Amplitudes n W) :
    CoherentOperation n W → Amplitudes n W
  | .gate g => g.act s
  | .read oracle => fun i z => s i ((oracle i (bits i)).symm z)

/-- An executed material permutation contributes one raw query to the tape's cost. -/
@[expose] public def CoherentOperation.isRead {n : ℕ} {W : Type*} [Fintype W] :
    CoherentOperation n W → Bool
  | .gate _ => false
  | .read _ => true

/-- Run the operation tape in program order. -/
@[expose] public noncomputable def coherentRun {n : ℕ} {W : Type*} [Fintype W]
    (bits : Fin n → Bool) (s : Amplitudes n W) (ops : List (CoherentOperation n W)) :
    Amplitudes n W :=
  ops.foldl (CoherentOperation.step bits) s

/-- Squared mass in the output basis configurations with an accepted classical readout. -/
@[expose] public noncomputable def outputMass {n : ℕ} {W : Type*} [Fintype W]
    (s : Amplitudes n W) (accept : Fin n → W → Prop) : ℝ := by
  classical
  exact ∑ i : Fin n, ∑ z : W, if accept i z then (s i z)^2 else 0

/-- A read permutes amplitudes separately in each address fibre. -/
private theorem addressMass_read {n : ℕ} {W : Type*} [Fintype W]
    (oracle : Fin n → Bool → W ≃ W) (x : Fin n → Bool) (s : Amplitudes n W) (i : Fin n) :
    addressMass (CoherentOperation.step x s (.read oracle)) i = addressMass s i := by
  exact (oracle i (x i)).symm.sum_comp (fun z => (s i z)^2)

/-- Each operation preserves normalization. -/
public theorem coherent_step_mass {n : ℕ} {W : Type*} [Fintype W]
    (op : CoherentOperation n W) (x : Fin n → Bool) (s : Amplitudes n W) :
    stateMass (op.step x s) = stateMass s := by
  cases op with
  | gate g => exact g.preservesMass s
  | read oracle =>
    exact Finset.sum_congr rfl fun i _ => addressMass_read oracle x s i

/-- Across neighbouring inputs, a read can change the squared distance only
in the flipped address fibre. Its increase is bounded by twice the sum of
the two pre-query masses at that address. -/
public theorem coherent_read_distance_step {n : ℕ} {W : Type*} [Fintype W]
    (oracle : Fin n → Bool → W ≃ W) (i : Fin n) (x : Fin n → Bool)
    (s t : Amplitudes n W) :
    stateDistance (CoherentOperation.step x s (.read oracle))
        (CoherentOperation.step (flipMaterial i x) t (.read oracle)) ≤
      stateDistance s t + 2 * (addressMass s i + addressMass t i) := by
  let a := CoherentOperation.step x s (.read oracle)
  let b := CoherentOperation.step (flipMaterial i x) t (.read oracle)
  have hf : ∀ j : Fin n, addressDistance a b j ≤
      addressDistance s t j + if j = i then 2 * (addressMass s i + addressMass t i) else 0 := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl]
      have hd : addressDistance a b i ≤ 2 * (addressMass a i + addressMass b i) := by
        unfold addressDistance addressMass
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun z _ => by nlinarith only [sq_nonneg (a i z + b i z)]
      rw [addressMass_read, addressMass_read] at hd
      exact hd.trans (le_add_of_nonneg_left
        (Finset.sum_nonneg fun z _ => sq_nonneg (s i z - t i z)))
    · have hbit : flipMaterial i x j = x j := by simp [flipMaterial, hj]
      rw [ite_eq_right hj, add_zero]
      apply le_of_eq
      simp only [addressDistance, a, b, CoherentOperation.step, hbit]
      exact (oracle j (x j)).symm.sum_comp (fun z => (s j z - t j z)^2)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hf j
  simpa only [stateDistance, a, b, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hs

/-- Cumulative squared distance over all oriented edges of the promise cube. -/
@[expose] public noncomputable def cubeDistance {n : ℕ} {W : Type*} [Fintype W]
    (state : (Fin n → Bool) → Amplitudes n W) : ℝ :=
  ∑ x : Fin n → Bool, ∑ i : Fin n, stateDistance (state x) (state (flipMaterial i x))

/-- A single raw read increases the edge sum by at most four times the number of
inputs. Each address fibre is charged once per input in each direction. -/
private theorem cube_step {n : ℕ} {W : Type*} [Fintype W]
    (op : CoherentOperation n W) (state : (Fin n → Bool) → Amplitudes n W)
    (hunit : ∀ x, stateMass (state x) = 1) :
    cubeDistance (fun x => op.step x (state x)) ≤
      cubeDistance state + 4 * (Fintype.card (Fin n → Bool) : ℝ) *
        (if op.isRead then 1 else 0) := by
  cases op with
  | gate g =>
    simp [cubeDistance, CoherentOperation.step, CoherentOperation.isRead, g.preservesDistance]
  | read oracle =>
    have hleft : (∑ x : Fin n → Bool, ∑ i : Fin n, addressMass (state x) i) =
        (Fintype.card (Fin n → Bool) : ℝ) := by
      change (∑ x : Fin n → Bool, stateMass (state x)) = _
      simp [hunit]
    have hright : (∑ x : Fin n → Bool, ∑ i : Fin n, addressMass (state (flipMaterial i x)) i) =
        (Fintype.card (Fin n → Bool) : ℝ) := by
      rw [Finset.sum_comm]
      have he (i : Fin n) : (∑ x : Fin n → Bool, addressMass (state (flipMaterial i x)) i) =
          ∑ x : Fin n → Bool, addressMass (state x) i :=
        (flipMaterialEquiv i).sum_comp (fun x => addressMass (state x) i)
      simp only [he]
      rw [Finset.sum_comm, hleft]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun (x : Fin n → Bool) _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
        coherent_read_distance_step oracle i x (state x) (state (flipMaterial i x))))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    unfold cubeDistance
    rw [hleft, hright] at h
    simp only [CoherentOperation.isRead, ite_true, mul_one]
    linarith only [h]

/-- The integrated edge-distance bound charges precisely the raw-read operations
in an actual execution of the tape. -/
public theorem coherentRun_cube_bound {n : ℕ} {W : Type*} [Fintype W]
    (ops : List (CoherentOperation n W)) (state : (Fin n → Bool) → Amplitudes n W)
    (hunit : ∀ x, stateMass (state x) = 1) :
    cubeDistance (fun x => coherentRun x (state x) ops) ≤
      cubeDistance state + 4 * (Fintype.card (Fin n → Bool) : ℝ) *
        (ops.countP CoherentOperation.isRead : ℝ) := by
  induction ops generalizing state with
  | nil => simp [coherentRun]
  | cons op ops ih =>
    let next := fun x => op.step x (state x)
    have hn : ∀ x, stateMass (next x) = 1 := fun x => (coherent_step_mass op x _).trans (hunit x)
    have h := ih next hn
    change cubeDistance (fun x => coherentRun x (next x) ops) ≤ _ at h
    change cubeDistance (fun x => coherentRun x (next x) ops) ≤ _
    have hstep := cube_step op state hunit
    cases hr : op.isRead <;> simp [hr, Nat.cast_add, Nat.cast_one] at * <;>
      linarith only [h, hstep]

/-- The mass of a coherent execution is conserved by all of its operations. -/
public theorem coherentRun_mass {n : ℕ} {W : Type*} [Fintype W]
    (ops : List (CoherentOperation n W)) (x : Fin n → Bool) (s : Amplitudes n W) :
    stateMass (coherentRun x s ops) = stateMass s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    change stateMass (coherentRun x (op.step x s) rest) = _
    rw [ih, coherent_step_mass]

/-- Disjoint acceptance masks use disjoint parts of the available output mass. -/
private theorem outputMass_disjoint {n : ℕ} {W : Type*} [Fintype W]
    (t : Amplitudes n W) (ok other : Fin n → W → Prop)
    (hd : ∀ i z, ¬ (ok i z ∧ other i z)) :
    outputMass t ok + outputMass t other ≤ stateMass t := by
  classical
  simp only [outputMass, stateMass, addressMass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro z _
  by_cases h : ok i z
  · have hh : ¬ other i z := fun hc => hd i z ⟨h, hc⟩
    simp [h, hh]
  · by_cases hh : other i z
    · simp [h, hh]
    · simp [h, hh, sq_nonneg]

/-- A bounded-error readout on disjoint outputs separates the final amplitude
tables by a constant squared distance. The proof uses the measured basis
probabilities directly, including their normalization. -/
public theorem coherent_output_separation {n : ℕ} {W : Type*} [Fintype W]
    (s t : Amplitudes n W) (accept other : Fin n → W → Prop)
    (hs : stateMass s = 1) (ht : stateMass t = 1)
    (ha : 2 / 3 ≤ outputMass s accept) (hb : 2 / 3 ≤ outputMass t other)
    (hd : ∀ i z, ¬ (accept i z ∧ other i z)) :
    1 / 36 ≤ stateDistance s t := by
  classical
  have hdis := outputMass_disjoint t accept other hd
  have hdelta : outputMass s accept - outputMass t accept ≤
      6 * stateDistance s t + (1 / 12) * (stateMass s + stateMass t) := by
    simp only [outputMass, ← Finset.sum_sub_distrib]
    simp only [stateDistance, addressDistance, stateMass, addressMass, mul_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro z _
    by_cases h : accept i z
    · simp only [h, ite_true]
      nlinarith only [sq_nonneg (12 * (s i z - t i z) - (s i z + t i z)),
        sq_nonneg (s i z - t i z)]
    · simp only [h, ite_false, sub_self]
      positivity
  linarith only [hs, ht, ha, hb, hdis, hdelta]

/-- Every bounded-error uniform certificate algorithm uses a linear number of
coherent material queries. The factor 144 comes from the squared-distance
estimate; the charged count is the number of read opcodes executed. -/
public theorem coherent_read_lower_bound {n : ℕ} {W α : Type*} [Fintype W]
    (ops : List (CoherentOperation n W)) (initial : Amplitudes n W)
    (readout : Fin n → W → α) (good : (Fin n → Bool) → α → Prop)
    (hunit : stateMass initial = 1)
    (hdisjoint : ∀ x i out, ¬ (good x out ∧ good (flipMaterial i x) out))
    (hsuccess : ∀ x, 2 / 3 ≤ outputMass (coherentRun x initial ops) (fun i z => good x (readout i z))) :
    n ≤ 144 * ops.countP CoherentOperation.isRead := by
  let final := fun x => coherentRun x initial ops
  have hmass (x : Fin n → Bool) : stateMass (final x) = 1 :=
    (coherentRun_mass ops x initial).trans hunit
  have hsep (x : Fin n → Bool) (i : Fin n) : 1 / 36 ≤ stateDistance (final x) (final (flipMaterial i x)) :=
    coherent_output_separation _ _ _ _ (hmass x) (hmass (flipMaterial i x))
      (hsuccess x) (hsuccess _) (fun j z => hdisjoint x i (readout j z))
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun (x : Fin n → Bool) _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ => hsep x i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lower
  change _ ≤ cubeDistance final at lower
  have upper := coherentRun_cube_bound ops (fun _ => initial) (fun _ => hunit)
  simp only [show cubeDistance (fun _ : Fin n → Bool => initial) = 0 by
    simp [cubeDistance, stateDistance, addressDistance], zero_add] at upper
  let M := (Fintype.card (Fin n → Bool) : ℝ)
  have hM : 0 < M := by
    have : 0 < Fintype.card (Fin n → Bool) := Fintype.card_pos
    exact Nat.cast_pos.mpr this
  have h := lower.trans upper
  change M * ((n : ℝ) * (1 / 36)) ≤ 4 * M * (ops.countP CoherentOperation.isRead : ℝ) at h
  have h' : M * (n : ℝ) ≤ M * (144 * (ops.countP CoherentOperation.isRead : ℝ)) := by
    linarith only [h]
  have hq : (n : ℝ) ≤ 144 * (ops.countP CoherentOperation.isRead : ℝ) :=
    (mul_le_mul_iff_right₀ hM).mp h'
  exact_mod_cast hq

end QuantumFluidAdvantage.WallFluxQuantumWeightConstruction
