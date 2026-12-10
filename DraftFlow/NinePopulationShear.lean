module
public import DraftFlow.WallReadout

namespace DraftFlow.Shear
@[expose] public section
open Real

/-- The three populations at one fixed transverse abscissa. -/
structure HorizontalRow where
  negative : ℝ
  rest : ℝ
  positive : ℝ

noncomputable def HorizontalRow.mass (row : HorizontalRow) : ℝ :=
  row.negative+row.rest+row.positive

noncomputable def HorizontalRow.momentum (row : HorizontalRow) : ℝ :=
  row.positive-row.negative

def HorizontalRow.reverse (row : HorizontalRow) : HorizontalRow :=
  ⟨row.positive,row.rest,row.negative⟩

noncomputable def equilibrium (w wx cx u : ℝ) : ℝ :=
  w*wx*(1+3*cx*u+(9/2)*(cx*u)^2-(3/2)*u^2)

noncomputable def equilibriumRow (w u : ℝ) : HorizontalRow :=
  ⟨equilibrium w (1/6) (-1) u,equilibrium w (2/3) 0 u,equilibrium w (1/6) 1 u⟩

theorem equilibrium_row (w u : ℝ) :
    (equilibriumRow w u).mass = w ∧ (equilibriumRow w u).momentum = w*u := by
  constructor <;> simp only [equilibriumRow, equilibrium, HorizontalRow.mass,
    HorizontalRow.momentum] <;> ring

/-- When the source is absent the incoming row is the reflected outgoing
row at the current site. Its horizontal abscissa reverses under bounce-back. -/
noncomputable def streamedRow (w u : ℝ) : Option ℝ → HorizontalRow
  | some v => equilibriumRow w v
  | none => (equilibriumRow w u).reverse

noncomputable def ghost (u : ℝ) (v : Option ℝ) : ℝ := v.getD (-u)

theorem streamed_row (w u : ℝ) (v : Option ℝ) :
    (streamedRow w u v).mass = w ∧
      (streamedRow w u v).momentum = w*ghost u v := by
  cases v with
  | some v => exact equilibrium_row w v
  | none =>
    obtain ⟨hm,hj⟩ := equilibrium_row w u
    change (equilibriumRow w u).positive+(equilibriumRow w u).rest+
      (equilibriumRow w u).negative = w ∧
      (equilibriumRow w u).negative-(equilibriumRow w u).positive = w*(-u)
    simp only [HorizontalRow.mass, HorizontalRow.momentum] at hm hj
    constructor
    · linarith
    · rw [mul_neg]
      linarith

/-- S11 line 329: take moments of all nine actual post-stream populations.
The absent-source rule includes the single-row channel with both ghosts. -/
theorem nine_population_step (u : ℝ) (lower upper : Option ℝ) :
    let l := streamedRow (1/6) u lower
    let c := equilibriumRow (2/3) u
    let r := streamedRow (1/6) u upper
    l.mass+c.mass+r.mass = 1 ∧ r.mass-l.mass = 0 ∧
      l.momentum+c.momentum+r.momentum = (ghost u lower+4*u+ghost u upper)/6 := by
  dsimp only
  obtain ⟨lm,lj⟩ := streamed_row (1/6) u lower
  obtain ⟨cm,cj⟩ := equilibrium_row (2/3) u
  obtain ⟨rm,rj⟩ := streamed_row (1/6) u upper
  rw [lm,cm,rm,lj,cj,rj]
  refine ⟨by norm_num, by norm_num, ?_⟩
  ring

/-- The outgoing row reverses its horizontal momentum, so the single-wall
transfer in S11 is twice its momentum before reflection. -/
theorem bounce_transfer (u : ℝ) :
    (equilibriumRow (1/6) u).momentum -
      (streamedRow (1/6) u none).momentum = u/3 := by
  rw [(equilibrium_row (1/6) u).2, (streamed_row (1/6) u none).2]
  dsimp [ghost]
  ring

theorem midpoint_sine {H : ℕ} (hH : 0 < H) :
    (1/2:ℝ) ≤ sineAt (π/H) ((H/2 : ℕ):ℝ) := by
  let j : ℕ := H/2
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  have hlo : (H:ℝ) ≤ 2*(j:ℝ)+1 := by
    exact_mod_cast (show H ≤ 2*j+1 by dsimp [j]; omega)
  have hhi : 4*(j:ℝ)+2 ≤ 3*(H:ℝ) := by
    exact_mod_cast (show 4*j+2 ≤ 3*H by dsimp [j]; omega)
  let x := ((j:ℝ)+1/2)/H
  have hx0 : 1/2 ≤ x := (le_div_iff₀ hp).2 (by linarith)
  have hx1 : x ≤ 3/4 := (div_le_iff₀ hp).2 (by linarith)
  have hs := le_sin_mul (show 0 ≤ 2*(1-x) by linarith)
    (show 2*(1-x) ≤ 1 by linarith)
  rw [show π/2*(2*(1-x)) = π-π*x by ring, sin_pi_sub] at hs
  have eqn : sineAt (π/H) j = sin (π*x) := by
    unfold sineAt x
    congr 1
    ring
  change (1/2:ℝ) ≤ sineAt (π/H) j
  rw [eqn]
  linarith

/-- The same rounded initial word controls any signed receiver with a known
gain. Instantiate gain at most one for velocity and at most 2t/3 for impulse. -/
theorem rounded_mode_word (A v gain : ℝ) {H : ℕ} (hH : 0<H) {δ : ℝ}
    (err : |v-A*sineAt (π/H) ((H/2 : ℕ):ℝ)| ≤ δ) :
    |gain*(v/sineAt (π/H) ((H/2 : ℕ):ℝ))-gain*A| ≤ 2*δ*|gain| := by
  let s := sineAt (π/H) ((H/2 : ℕ):ℝ)
  have hs : 1/2 ≤ s := midpoint_sine hH
  have sp : 0 < s := by linarith
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans err
  have h : |v/s-A| ≤ 2*δ := by
    rw [show v/s-A = (v-A*s)/s by field_simp [sp.ne'],
      abs_div, abs_of_pos sp, div_le_iff₀ sp]
    exact err.trans (by nlinarith [mul_nonneg δ0 (sub_nonneg.mpr hs)])
  change |gain*(v/s)-gain*A| ≤ 2*δ*|gain|
  rw [← mul_sub, abs_mul, mul_comm (2*δ)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end
end DraftFlow.Shear
