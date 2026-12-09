module

public import QuantumFluidAdvantage.QLBMCarlemanConservationBoundary.Geometry

/-!

# The two-column D2Q9 channel and its local BGK collision
-/

@[expose] public section

open Matrix
open scoped BigOperators

noncomputable section

namespace QuantumFluidAdvantage.QLBMCarlemanConservationBoundary
namespace D2Q9

/-- The two components of a D2Q9 velocity are indexed in the order `-1,0,1`. -/
abbrev Velocity := Fin 3 × Fin 3

/-- The signed component of the discrete velocity. -/
def speed (i : Fin 3) : ℤ := if i = 0 then -1 else if i = 1 then 0 else 1

/-- Opposite velocity components have opposite signed values. -/
theorem speed_rev (i : Fin 3) : speed i.rev = -speed i := by
  fin_cases i <;> decide

/-- The one-dimensional weights for the product D2Q9 quadrature. -/
def weight₁ (i : Fin 3) : ℝ := if i = 1 then 2/3 else 1/6

/-- D2Q9 weights with sound-speed square 1/3. -/
def weight (v : Velocity) : ℝ := weight₁ v.1 * weight₁ v.2

/-- All quadrature weights are positive. -/
theorem weight_pos (v : Velocity) : 0 < weight v := by
  unfold weight weight₁
  split <;> split <;> norm_num

/-- The padded transverse axis consists of two physical columns and one solid column.
The longitudinal axis has exactly its physical period. -/
abbrev Ambient (Y : ℕ) := (ZMod 3 × ZMod Y) × Velocity

/-- Free streaming adds each component of the velocity modulo the corresponding axis length. -/
def cycle (Y : ℕ) : Equiv.Perm (Ambient Y) where
  toFun u := ((u.1.1 + speed u.2.1, u.1.2 + speed u.2.2), u.2)
  invFun u := ((u.1.1 - speed u.2.1, u.1.2 - speed u.2.2), u.2)
  left_inv u := by
    rcases u with ⟨⟨x, y⟩, v⟩
    simp
  right_inv u := by
    rcases u with ⟨⟨x, y⟩, v⟩
    simp

/-- Reverse both components while keeping the position. -/
def reverse (Y : ℕ) : Equiv.Perm (Ambient Y) where
  toFun u := (u.1, u.2.1.rev, u.2.2.rev)
  invFun u := (u.1, u.2.1.rev, u.2.2.rev)
  left_inv u := by
    rcases u with ⟨x, s, t⟩
    simp
  right_inv u := by
    rcases u with ⟨x, s, t⟩
    simp

/-- The two-column channel with actual periodic padding and bounce-back at the solid column. -/
def channel (Y : ℕ) : Geometry (Ambient Y) where
  fluid u := u.1.1 = 0 ∨ u.1.1 = 1
  cycle := cycle Y
  reverse := reverse Y
  reverse_involutive u := (reverse Y).left_inv u
  reverse_fluid _ := Iff.rfl
  reverse_cycle u := by
    rcases u with ⟨⟨x, y⟩, s, t⟩
    simp [cycle, reverse, speed_rev, add_assoc]

instance (Y : ℕ) : DecidablePred (channel Y).fluid :=
  fun u => inferInstanceAs (Decidable (u.1.1 = 0 ∨ u.1.1 = 1))

/-- Physical sources of the concrete channel. -/
abbrev Address (Y : ℕ) := (channel Y).Address

/-- The only clipped links are leftward at column 0 and rightward at column 1. -/
theorem channel_keep {Y : ℕ} (u : Address Y) :
    (channel Y).keep u ↔
      ¬ ((u.val.1.1 = 0 ∧ u.val.2.1 = 0) ∨ (u.val.1.1 = 1 ∧ u.val.2.1 = 2)) := by
  rcases u with ⟨⟨⟨x,y⟩,s,t⟩,hx⟩
  change x = 0 ∨ x = 1 at hx
  change (x + (speed s : ZMod 3) = 0 ∨ x + (speed s : ZMod 3) = 1) ↔
    ¬ ((x = 0 ∧ s = 0) ∨ (x = 1 ∧ s = 2))
  rcases hx with rfl | rfl <;> fin_cases s <;> decide

/-- Enumerate the fluid addresses by the two columns, each longitudinal site and each velocity. -/
def addresses (Y : ℕ) : (Fin 2 × (ZMod Y × Velocity)) ≃ Address Y where
  toFun u := ⟨((if u.1 = 0 then 0 else 1, u.2.1), u.2.2), by
    change (if u.1 = 0 then (0 : ZMod 3) else 1) = 0 ∨
      (if u.1 = 0 then (0 : ZMod 3) else 1) = 1
    split <;> simp⟩
  invFun u := (if u.val.1.1 = 0 then 0 else 1, u.val.1.2, u.val.2)
  left_inv u := by
    rcases u with ⟨i,y,v⟩
    fin_cases i <;> rfl
  right_inv u := by
    rcases u with ⟨⟨⟨x,y⟩,v⟩,hx⟩
    change x = 0 ∨ x = 1 at hx
    apply Subtype.ext
    rcases hx with rfl | rfl <;> rfl

/-- Each longitudinal site contributes eighteen physical position-velocity addresses. -/
theorem address_card (Y : ℕ) [NeZero Y] : Fintype.card (Address Y) = 18 * Y := by
  rw [← Fintype.card_congr (addresses Y)]
  simp [Fintype.card_prod, Velocity, mul_left_comm, mul_comm]

/-- Every column and longitudinal site contributes three outgoing directions. -/
theorem outgoing_card (Y : ℕ) [NeZero Y] :
    Fintype.card {u : Address Y // ¬ (channel Y).keep u} = 6 * Y := by
  let e : (Fin 2 × (ZMod Y × Fin 3)) ≃ {u : Address Y // ¬ (channel Y).keep u} :=
    { toFun := fun a => ⟨addresses Y (a.1, a.2.1, (if a.1 = 0 then 0 else 2, a.2.2)), by
        rw [channel_keep, not_not]
        rcases a with ⟨i,y,t⟩
        fin_cases i
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩⟩
      invFun := fun u => ((addresses Y).symm u.val |>.1, u.val.val.1.2, u.val.val.2.2)
      left_inv := by
        rintro ⟨i,y,t⟩
        fin_cases i <;> rfl
      right_inv := by
        rintro ⟨⟨⟨⟨x,y⟩,s,t⟩,hx⟩,hk⟩
        rw [channel_keep, not_not] at hk
        change (x = 0 ∧ s = 0) ∨ (x = 1 ∧ s = 2) at hk
        rcases hk with ⟨hx, hs⟩ | ⟨hx, hs⟩ <;> subst x <;> subst s <;> rfl }
  rw [← Fintype.card_congr e]
  simp [Fintype.card_prod, mul_left_comm, mul_comm]

/-- Exact full-tensor rank in the family of two-column channels. -/
theorem channel_rank (Y k : ℕ) [NeZero Y] :
    ((channel Y).discrepancy ℝ k).rank = (18 * Y)^k - (12 * Y)^k := by
  classical
  rw [(channel Y).discrepancy_rank, address_card, outgoing_card]
  congr 2
  omega

/-- Density of a single-site distribution. -/
def density (f : Velocity → ℝ) : ℝ := ∑ c, f c

/-- Transverse momentum of a single-site distribution. -/
def momentumX (f : Velocity → ℝ) : ℝ := ∑ c, (speed c.1 : ℝ) * f c

/-- Longitudinal momentum of a single-site distribution. -/
def momentumY (f : Velocity → ℝ) : ℝ := ∑ c, (speed c.2 : ℝ) * f c

/-- The frozen quadratic BGK equilibrium at reference density 1 and sound-speed square 1/3. -/
def equilibrium (ρ jx jy : ℝ) (v : Velocity) : ℝ :=
  let cj := (speed v.1 : ℝ) * jx + (speed v.2 : ℝ) * jy
  weight v * (ρ + 3 * cj + (3/2) * (3 * cj^2 - (jx^2 + jy^2)))

/-- The D2Q9 product quadrature reproduces all three prescribed local moments. -/
theorem equilibrium_moments (ρ jx jy : ℝ) :
    density (equilibrium ρ jx jy) = ρ ∧
      momentumX (equilibrium ρ jx jy) = jx ∧
      momentumY (equilibrium ρ jx jy) = jy := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [density, momentumX, momentumY, equilibrium, weight, weight₁, speed,
      Fintype.sum_prod_type, Fin.sum_univ_three] <;> ring

/-- The local polynomial collision with arbitrary relaxation coefficient. -/
def collide (ω : ℝ) (f : Velocity → ℝ) (v : Velocity) : ℝ :=
  f v + ω * (equilibrium (density f) (momentumX f) (momentumY f) v - f v)

/-- Relaxation preserves a linear moment whenever the equilibrium has that moment. -/
private theorem moment_relaxation (ω : ℝ) (m f eq : Velocity → ℝ)
    (h : ∑ c, m c * eq c = ∑ c, m c * f c) :
    (∑ c, m c * (f c + ω * (eq c - f c))) = ∑ c, m c * f c := by
  calc
    _ = ∑ c, (m c * f c + ω * (m c * eq c - m c * f c)) := by
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      h, sub_self, mul_zero, add_zero]

/-- The polynomial BGK collision preserves density and both momentum components locally. -/
theorem collision_conserves (ω : ℝ) (f : Velocity → ℝ) :
    density (collide ω f) = density f ∧
      momentumX (collide ω f) = momentumX f ∧ momentumY (collide ω f) = momentumY f := by
  obtain ⟨hρ,hx,hy⟩ := equilibrium_moments (density f) (momentumX f) (momentumY f)
  refine ⟨?_, moment_relaxation ω (fun c => speed c.1) f _ hx,
    moment_relaxation ω (fun c => speed c.2) f _ hy⟩
  let e := equilibrium (density f) (momentumX f) (momentumY f)
  have hρ' : (∑ c, e c) = ∑ c, f c := hρ
  change (∑ c, (f c + ω * (e c - f c))) = ∑ c, f c
  simpa only [one_mul] using (moment_relaxation ω (fun _ => 1) f e
    (by simpa only [one_mul] using hρ'))

/-- The exact staggered transverse momentum of the physical witness. -/
def phase (ξ : ℝ) (x : ZMod 3) : ℝ := if x = 0 then -ξ else ξ

/-- The local equilibrium populations in the staggered channel state. -/
def populations (ξ : ℝ) (x : ZMod 3) : Velocity → ℝ :=
  equilibrium 1 (phase ξ x) 0

/-- One physical amplitude is a population minus the homogeneous reference weight. -/
def fluctuationAt (ξ : ℝ) (x : ZMod 3) (c : Velocity) : ℝ :=
  populations ξ x c - weight c

/-- The same fluctuation as a vector on the physical address space. -/
def fluctuation (Y : ℕ) (ξ : ℝ) (u : Address Y) : ℝ :=
  fluctuationAt ξ u.val.1.1 u.val.2

/-- The witness is an exact BGK fixed point at each site for every relaxation coefficient. -/
theorem witness_collision (ω ξ : ℝ) (x : ZMod 3) :
    collide ω (populations ξ x) = populations ξ x := by
  obtain ⟨hρ,hx,hy⟩ := equilibrium_moments 1 (phase ξ x) 0
  ext v
  unfold collide
  rw [show density (populations ξ x) = 1 from hρ,
    show momentumX (populations ξ x) = phase ξ x from hx,
    show momentumY (populations ξ x) = 0 from hy]
  simp [populations]

/-- All populations on the two-phase orbit remain strictly positive for the prescribed Mach range. -/
theorem witness_positive (ξ : ℝ) (h₁ : -(1/12 : ℝ) ≤ ξ) (h₂ : ξ ≤ 1/12)
    (x : ZMod 3) (v : Velocity) : 0 < populations ξ x v := by
  rcases v with ⟨s,t⟩
  unfold populations equilibrium
  apply mul_pos (weight_pos _)
  by_cases hx : x = 0 <;> fin_cases s <;>
    norm_num [phase, hx, speed] <;>
    nlinarith [mul_nonneg (show 0 ≤ ξ + 1/12 by linarith)
      (show 0 ≤ 1/12 - ξ by linarith), sq_nonneg ξ]

/-- Density is one, transverse momentum is staggered and longitudinal momentum is zero.
Consequently the local squared Mach number is `3 * ξ^2`. -/
theorem witness_mach (ξ : ℝ) (x : ZMod 3) :
    density (populations ξ x) = 1 ∧ momentumX (populations ξ x) = phase ξ x ∧
      momentumY (populations ξ x) = 0 ∧
      (momentumX (populations ξ x)^2 + momentumY (populations ξ x)^2) /
        (density (populations ξ x)^2 * (1/3)) = 3 * ξ^2 := by
  obtain ⟨hρ,hx,hy⟩ := equilibrium_moments 1 (phase ξ x) 0
  refine ⟨hρ,hx,hy,?_⟩
  rw [show density (populations ξ x) = 1 from hρ,
    show momentumX (populations ξ x) = phase ξ x from hx,
    show momentumY (populations ξ x) = 0 from hy]
  by_cases h : x = 0 <;> simp [phase, h] <;> ring

end D2Q9
end QuantumFluidAdvantage.QLBMCarlemanConservationBoundary
