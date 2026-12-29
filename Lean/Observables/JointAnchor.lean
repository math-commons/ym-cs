import JointRun
import OctaveSqueeze

/-!
# The guard also supplies the missing lower bound on the square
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

lemma JointChain.ceiling (a : Trace F) (u : JointChain F d R b₀) (n : ℕ) :
    mainCost F d (side R n) ≤ 1/32 :=
  (le_max_left _ _).trans (u.cap_jointMajor a n)

lemma JointChain.ground (a : Trace F) (u : JointChain F d R b₀) (p : 0 < e) :
    ∀ᶠ n : ℕ in atTop, -e ≤ mainCost F d (side R n) := by
  obtain ⟨N,w⟩ := eventually_atTop.mp (u.limit.eventually (gt_mem_nhds (half_pos p)))
  let X := fun n => max (-mainCost F d (side R n)) 0
  have b (m) : X m ≤ |log d * (d:ℝ)| := by
    have h := side_pos u.pos m
    have j := cost_min a h (mul_pos two_pos h) (mul_pos two_pos h) d
    exact max_le (by unfold mainCost; linarith only [j,le_abs_self (log d*(d:ℝ))]) (abs_nonneg _)
  filter_upwards [eventually_ge_atTop N] with n g
  have t : X n ≤ e := by
    refine SquareSequence.upper_trap b (n:=n) fun m k => ?_
    have j := combined_upper a (side_pos u.pos m) (u.guard m)
    have l := w m (g.trans k)
    unfold X
    rw [side_succ]
    rcases max_choice (-mainCost F d (side R m)) 0 with r|r
    · rw [r]
      exact le_trans (by linarith only [j,l,le_max_right (-mainCost F d (side R m)) 0,r])
        (le_max_left _ _)
    rw [r]
    exact le_trans (by linarith only [p]) (le_max_right _ _)
  exact neg_le.mp ((le_max_left _ _).trans t)

theorem JointChain.square (a : Trace F) (u : JointChain F d R b₀) :
    Tendsto (fun n => mainCost F d (side R n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [u.ground a (half_pos p),u.shrink a (half_pos p)] with n r t
  rw [Real.dist_eq,sub_zero,abs_lt]
  have b : mainCost F d (side R n) ≤ ε/2 := (le_max_left _ _).trans t
  constructor <;> linarith only [p,b,r]

#print axioms JointChain.ceiling
#print axioms JointChain.ground
#print axioms JointChain.square

end YMCS.Five.Exterior.Slab.Band
