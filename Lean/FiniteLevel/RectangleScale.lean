import RectangleTwelve
/-!
# Converting a bounded number of dilations into a physical rate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}
variable {M A U B W C Z m : ℕ}

def numer : List Row → ℕ
  | [] => 1
  | i::xs => (i.steps+1)*numer xs

def denom : List Row → ℕ
  | [] => 1
  | i::xs => i.steps*denom xs

lemma span_eq (xs : List Row) : span xs = (numer xs:ℝ)/denom xs := by
  induction xs with
  | nil => simp [span,numer,denom]
  | cons i xs ih =>
    rw [span,ih,factor,numer,denom,div_mul_div_comm]
    push_cast
    rfl

lemma span_bound {xs : List Row} (e : numer xs ≤ n * denom xs) : span xs ≤ n := by
  rw [span_eq]
  rcases (Nat.zero_le (denom xs)).eq_or_lt with r|r
  · rw [← r,Nat.cast_zero,div_zero]
    positivity
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast e

structure Test (x y : ℝ) : Prop where
  pos : 0 < y
  run : ∀ {F : Box} {R : ℝ}, Trace F → 0 < R → Slab.defect F R ≤ x →
    Slab.defect F (R*y) ≤ 1/10

lemma square_start
    (b : Slab.defect F R ≤ 1 - powerPair 2 (ratio M A)) :
    Wins F R 2 (ratio M A) := by
  rw [defect_eq] at b
  unfold Wins Meets
  linarith only [b]

theorem simple : Test (3/25) (span twelve) := by
  refine ⟨?_,?_⟩
  · rw [span_eq]
    exact div_pos (by exact_mod_cast (by decide : 0 < numer twelve))
      (by exact_mod_cast (by decide : 0 < denom twelve))
  intro F R h c b
  have d : 3/25 ≤ 1-powerPair 2 (ratio 1000000000 68600000) := by
    rw [square_ratio (by decide) (by decide)]
    norm_num
  exact (Rectangle.run (by decide) twelve_pass h c (square_start (b.trans d))).2

theorem simple_scale : span twelve ≤ 22 :=
  by exact_mod_cast span_bound (xs:=twelve) (n:=22) (by decide)

#print axioms span_eq
#print axioms span_bound
#print axioms simple
#print axioms simple_scale
end YMCS.Marked.FiniteLevel.Rectangle
