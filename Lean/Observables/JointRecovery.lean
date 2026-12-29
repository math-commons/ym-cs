import JointFeedback

/-!
# Recovering the two individual rectangular lower bounds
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
variable {H J τ : ℝ} {A M U V : ℕ → ℝ}

lemma reverse_double (h : ∀ n, |X n| ≤ B)
    (u : Tendsto (fun n => X (n+1)+2*X n) atTop (𝓝 0)) : Tendsto X atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨N,v⟩ := eventually_atTop.mp (u.eventually (Metric.ball_mem_nhds _ (half_pos p)))
  filter_upwards [eventually_ge_atTop N] with n j
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt (SquareSequence.upper_trap h (n:=n) ?_) (half_lt_self p)
  intro m i
  have b := v m (j.trans i)
  change dist (X (m+1)+2*X m) 0 < ε/2 at b
  rw [Real.dist_eq,sub_zero] at b
  have k := abs_sub (X (m+1)+2*X m) (X (m+1))
  rw [add_sub_cancel_left,abs_mul,abs_of_pos two_pos] at k
  linarith only [k,b]

theorem JointChain.middle (a : Trace F) (u : JointChain F d R b₀) :
    Tendsto (fun n => middleCost F d (side R n)) atTop (𝓝 0) :=
  reverse_double (u.bounded a) (u.feedback a)

lemma JointChain.first (a : Trace F) (u : JointChain F d R b₀) :
    Tendsto (fun n => leftCost F d (side R n)) atTop (𝓝 0) := by
  have j := ((((u.square a).const_mul 2).add (u.central a)).sub (u.middle a)).div_const 2
  rw [mul_zero,add_zero,sub_zero,zero_div] at j
  refine j.congr fun n => ?_
  dsimp only [nextCost,leftCost]
  rw [middle_eq a (side_pos u.pos n)]
  ring

def sideError (F : Box) (d : ℕ) (R : ℝ) (b₀ : ℕ → ℝ) (n : ℕ) :=
  b₀ n+3*|leftCost F d (side R n)|

theorem JointChain.sides (a : Trace F) (u : JointChain F d R b₀) :
    Tendsto (sideError F d R b₀) atTop (𝓝 0) ∧
    ∀ n, 0 ≤ sideError F d R b₀ n ∧ Sides F d (side R n) (sideError F d R b₀ n) := by
  constructor
  · have v := u.limit.add ((u.first a).abs.const_mul 3)
    rw [abs_zero,mul_zero,add_zero] at v
    exact v
  intro n
  have i := u.nn n
  have b := u.guard n
  have g := le_abs_self (leftCost F d (side R n))
  have h := neg_le_abs (leftCost F d (side R n))
  have v := abs_nonneg (leftCost F d (side R n))
  unfold combined at b
  unfold sideError leftCost at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [i,b,g,h,v]

#print axioms reverse_double
#print axioms JointChain.middle
#print axioms JointChain.first
#print axioms JointChain.sides

end YMCS.Five.Exterior.Slab.Band
