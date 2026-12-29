import BandEighth

/-!
# A continuous lower bound for the third reading
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u : ℝ}

def secondB (d : ℕ) (x : ℝ) := d * exp (-(x/(d:ℝ)))
def fourthD (d : ℕ) (x y : ℝ) := secondB d (2*x+y)
def extra (d : ℕ) (x y : ℝ) :=
  -log ((d:ℝ) * adjust d (secondB d x) (fourthD d x y) / (fourthD d x y)^2) * d

lemma moments_as_costs (p : 0 < d) (f : ℝ → ℝ) (t : ℝ) :
    moment d f t 2 = secondB d (gapLog d f t*d) ∧
    moment d f t 4 = fourthD d (gapLog d f t*d) (gapLog d f (2*t)*d) := by
  have k : (0:ℝ) < d := by exact_mod_cast p
  constructor
  · rw [moment_second p,secondB,mul_div_cancel_right₀ _ k.ne']
  rw [moment,fourthD,secondB,gapLog,gapLog,← exp_log k]
  rw [← exp_add,exp_log k]
  push_cast
  congr 1
  rw [show 4*t=2*(2*t) by ring]
  field_simp
  ring

theorem extension (a : Trace F) (p : 0 < d) (h : 0 < t) (i : 0 < x) (j : 0 < y) :
    extra d (cost F d t x y) (cost F d (2*t) x y) ≤ cost F d (2*(2*t)) x y := by
  obtain ⟨X,b⟩ := a.lists i j
  let f := fun s => F s x y
  have u := eighth (moments_three b h p) (sums b h d (by decide : 0 < 4))
    (sums b h d (by decide : 0 < 8))
  have z : exp (-gapLog d f (2*(2*t))) ≤
      d * adjust d (moment d f t 2) (moment d f t 4) / moment d f t 4 ^ 2 := by
    rw [le_div_iff₀ (show 0 < moment d f t 4 ^ 2 from pow_pos (exp_pos _) _),moment_eighth p,mul_comm, mul_assoc,
      ← exp_add,add_neg_cancel,exp_zero,mul_one]
    exact mul_le_mul_of_nonneg_left u (Nat.cast_nonneg d)
  rw [(moments_as_costs p f t).1,(moments_as_costs p f t).2] at z
  have v := log_le_log (exp_pos _) z
  rw [log_exp] at v
  exact mul_le_mul_of_nonneg_right (neg_le.mp v) (Nat.cast_nonneg d)

lemma extra_zero (p : 0 < d) {Y : ℕ → ℝ} (a : Tendsto X atTop (𝓝 0))
    (b : Tendsto Y atTop (𝓝 0)) :
    Tendsto (fun n => extra d (X n) (Y n)) atTop (𝓝 0) := by
  have v : (0:ℝ) < d := by exact_mod_cast p
  have r {Z : ℕ → ℝ} (u : Tendsto Z atTop (𝓝 0)) :
      Tendsto (fun n => secondB d (Z n)) atTop (𝓝 (d:ℝ)) := by
    simpa [secondB] using (((u.div_const (d:ℝ)).neg.rexp).const_mul (d:ℝ))
  have h := r a
  have k : Tendsto (fun n => fourthD d (X n) (Y n)) atTop (𝓝 (d:ℝ)) :=
    r (by simpa using ((a.const_mul 2).add b))
  have w := (((k.const_mul 3).sub (h.const_mul 2)).add
    (((k.sub (h.const_mul 3)).add_const (2*(d:ℝ))).const_mul (factor d)))
  rw [show 3*(d:ℝ)-2*d+factor d*(d-3*d+2*d) = d by ring] at w
  have s := (w.const_mul (d:ℝ)).div (k.pow 2) (by positivity)
  rw [show (d:ℝ)*d/(d:ℝ)^2 = 1 by field_simp] at s
  have y := (s.log one_ne_zero).neg.mul_const (d:ℝ)
  rw [log_one,neg_zero,zero_mul] at y
  exact y

#print axioms moments_as_costs
#print axioms extension
#print axioms extra_zero

end YMCS.Five.Exterior.Slab.Band
