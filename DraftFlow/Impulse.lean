module
public import DraftFlow.Faces
namespace DraftFlow.Shear
@[expose] public section
open Finset Real

def sample (f : ℕ → ℝ) (j : ℕ) : ℕ → List ℝ
  | 0 => []
  | h+1 => f j :: sample f (j+1) h

@[simp] theorem sample_length (f : ℕ → ℝ) (j h : ℕ) : (sample f j h).length=h := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih => simp [sample,ih]

private theorem sample_bound (f : ℕ → ℝ) (j h : ℕ) (M : ℝ)
    (hm : ∀ (i : ℕ), (j ≤ i) → (i < j+h) → |f i| ≤ M) : Bounded M (sample f j h) := by
  induction h generalizing j with
  | zero => simp [sample,Bounded]
  | succ h ih =>
    intro v hv
    rw [sample,List.mem_cons] at hv
    rcases hv with rfl|hv
    · exact hm _ le_rfl (by omega)
    · exact ih (j+1) (fun i hi hi' => hm i (by omega) (by omega)) v hv

private theorem differences_sample (f : ℕ → ℝ) (j h : ℕ) :
    differences (sample f j (h+1)) = sample (fun i => f (i+1)-f i) j h := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih =>
    change _ :: differences (sample f (j+1) (h+1)) = _ :: sample _ (j+1) h
    rw [ih]

noncomputable def forceSum (u : List ℝ) (t : ℕ) := ∑ j ∈ range t, wall (evolve u j)

private theorem sweep_lin (c l m x y : ℝ) (xs ys : List ℝ) (hlen : xs.length=ys.length) :
    sweep (l-c*m) (x-c*y) (List.zipWith (fun a b => a-c*b) xs ys) =
    List.zipWith (fun a b => a-c*b) (sweep l x xs) (sweep m y ys) := by
  induction xs generalizing ys l m x y with
  | nil =>
    cases ys with
    | nil => simp [sweep]; ring
    | cons => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons,sweep,List.cons.injEq]
      exact ⟨by ring, ih _ _ _ _ _ hlen⟩

private theorem step_lin (c : ℝ) (u v : List ℝ) (hl : u.length=v.length) :
    step (List.zipWith (fun a b => a-c*b) u v) =
    List.zipWith (fun a b => a-c*b) (step u) (step v) := by
  cases u with
  | nil => cases v <;> simp_all [step]
  | cons x xs =>
    cases v with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [List.zipWith_cons_cons,step]
      rw [show -(x-c*y) = -x-c*(-y) by ring]
      exact sweep_lin c (-x) (-y) x y xs ys hl

private theorem sweep_length (l x : ℝ) (xs : List ℝ) : (sweep l x xs).length=xs.length+1 := by
  induction xs generalizing l x with
  | nil => rfl
  | cons _ _ ih => simp [sweep,ih]

private theorem evol_len (u : List ℝ) (t : ℕ) : (evolve u t).length=u.length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve,← ih]
    cases evolve u t <;> simp [step,sweep_length]

private theorem sum_lin (c : ℝ) (u v : List ℝ) (hl : u.length=v.length) :
    (List.zipWith (fun a b => a-c*b) u v).sum=u.sum-c*v.sum := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x xs ih =>
    cases v with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [List.zipWith_cons_cons,List.sum_cons,ih ys hl]
      ring

theorem force_linear (c : ℝ) (u v : List ℝ) (hl : u.length=v.length) (t : ℕ) :
    forceSum (List.zipWith (fun a b => a-c*b) u v) t = forceSum u t - c*forceSum v t := by
  have h (s : ℕ) : evolve (List.zipWith (fun a b => a-c*b) u v) s =
      List.zipWith (fun a b => a-c*b) (evolve u s) (evolve v s) := by
    induction s with
    | zero => rfl
    | succ s ih => simp only [evolve,ih]; apply step_lin; simpa [evol_len]
  simp only [forceSum,cumulative_impulse]
  rw [h, sum_lin c u v hl,
    sum_lin c (evolve u t) (evolve v t) (by simpa [evol_len])]
  ring

private theorem zip_sample (f g : ℕ → ℝ) (c : ℝ) (j h : ℕ) :
    List.zipWith (fun a b => a-c*b) (sample f j h) (sample g j h) =
      sample (fun i => f i-c*g i) j h := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih => simp [sample,ih]

/-- Uniform-in-time impulse estimate proved from the physical update itself.
No heat-kernel or spectral-expansion hypothesis. -/
theorem impulse_comb {G : Type*} [Monoid G] [DecidableEq G] (a : G) (H t : ℕ)
    (hh : 0<H) (hr : 0<orderOf a) (A : ℝ) (ha : 0≤A) :
    let s := fun j : ℕ => A*sineAt (π/H) j
    let u := fun j : ℕ => s j * ((if a^j=1 then 1 else 0 : ℕ):ℝ)
    |forceSum (sample u 0 H) t - (1/(orderOf a:ℝ))*forceSum (sample s 0 H) t| ≤ 20*A := by
  dsimp only
  let s := fun j : ℕ => A*sineAt (π/H) j
  let b := fun j : ℕ => ((if a^j=1 then 1 else 0 : ℕ):ℝ)
  let err := fun j : ℕ => s j*(b j-1/(orderOf a:ℝ))
  let prim := fun k : ℕ => ∑ j ∈ range k, err j
  have hp : (0:ℝ)<H := by exact_mod_cast hh
  have sb (j : ℕ) : |s j|≤A := by
    dsimp [s,sineAt]; rw [abs_mul,abs_of_nonneg ha]
    simpa using mul_le_mul_of_nonneg_left (abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩) ha
  have diff (i : ℕ) : |s (i+1)-s i| ≤ A*(π/H) := by
    dsimp [s,sineAt]
    rw [← mul_sub, abs_mul,abs_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    apply (abs_sin_sub_sin_le _ _).trans
    push_cast
    rw [show π/H*(i+1+1/2)-π/H*(i+1/2)=π/H by ring,abs_of_nonneg (by positivity)]
  have pb (k : ℕ) (hk : k≤H) : |prim k|≤5*A := by
    apply (discrepancy (fun j => b j-1/(orderOf a:ℝ)) s k (comb_prefix a hr)).trans
    have num : ((k-1:ℕ):ℝ) ≤ H := by exact_mod_cast (Nat.sub_le k 1).trans hk
    have sums := sum_le_sum (s := range (k-1)) (fun i _ => diff i)
    simp only [sum_const,card_range,nsmul_eq_mul] at sums
    have rate := mul_le_mul_of_nonneg_right num (show 0≤A*(π/H) by positivity)
    have cancel : (H:ℝ)*(A*(π/H))=A*π := by field_simp
    rw [cancel] at rate
    nlinarith [sb (k-1),mul_le_mul_of_nonneg_left Real.pi_le_four ha]
  have hb := sample_bound prim 0 (H+1) (5*A) (fun i _ hi => pb i (by omega))
  have wallBd := wall_discrepancy _ (by positivity : 0≤5*A) hb t
  rw [differences_sample] at wallBd
  have deriv (i : ℕ) : prim (i+1)-prim i=err i := by simp [prim,sum_range_succ]
  simp_rw [deriv] at wallBd
  have eqe : sample err 0 H = List.zipWith (fun x y => x-(1/(orderOf a:ℝ))*y)
      (sample (fun j => s j*b j) 0 H) (sample s 0 H) := by
    rw [zip_sample]; congr 1; funext j; dsimp [err]; ring
  change |forceSum (sample err 0 H) t| ≤ _ at wallBd
  rw [eqe,force_linear _ _ _ (by simp) t] at wallBd
  convert wallBd using 1; ring

end
end DraftFlow.Shear
