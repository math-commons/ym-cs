import ReachTransfer
/-!
# The first extrapolation pays for volume linear in the far side
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Recenter
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Arc

def heightLoss (r : ℕ) (R : ℝ) := rate r*(4*R)
def need (r : ℕ) (R : ℝ) := precision r R + loss r (heightLoss r R)
def crossCost (r : ℕ) (R : ℝ) := fare 16 (16*degree r) (need r R)
def total (r : ℕ) (R : ℝ) := expense (4*R) (crossCost r R)

lemma space (r : ℕ) : 16 ≤ 16*degree r := by linarith [degree_one r]

lemma need_nn (r : ℕ) (g : 4 ≤ R) : 0 ≤ need r R :=
  add_nonneg (expense_nn g (final_nn _)) (loss_nn _ (mul_nonneg
    (mul_nonneg (by norm_num) (log_nonneg (degree_one _))) (by linarith)))

lemma cross_nn (r : ℕ) (g : 4 ≤ R) : 0 ≤ crossCost r R :=
  fare_nn (by norm_num) (space _) (need_nn _ g)

lemma total_nn (r : ℕ) (g : 4 ≤ R) : 0 ≤ total r R :=
  expense_nn (by linarith) (cross_nn _ g)

theorem rectangle (a : Short F r t) (p : 4*degree r ≤ R) (l : t ≤ span (radius r)/8)
    (k : degree r * freeze r (total r R)*t ≤ 1/4)
    (i : 1 ≤ x) (j : x ≤ R) (u : 1 ≤ y) (v : y ≤ 4) :
    |atSquare F r 1 x y| ≤ exp (-need r R) := by
  have g : 4 ≤ R := by linarith [degree_one r]
  have h : (1:ℝ)/2 ≤ 1 := by norm_num
  have w : radius r ≤ 4*R := by unfold radius; linarith [degree_one r]
  have s := nested (four r) w
  have d := nested (four r) (show radius r ≤ 16*degree r by unfold radius; linarith [degree_one r])
  refine transfer (by norm_num) (space r) (need_nn r g)
    ((a.second i).lift (by norm_num) h r) ?_ u (by linarith)
  intro y q z
  refine Arc.read (x:=x) (f:=fun z => atSquare F r 1 z y) (by linarith : 4 ≤ 4*R)
    (cross_nn r g) ((a.first q).lift (by linarith) h r) ?_ i (by linarith)
  intro x f m
  exact a.cool l (total_nn r g) k ⟨f,by linarith only [s,m]⟩ ⟨q,by linarith only [d,z]⟩

#print axioms need_nn
#print axioms cross_nn
#print axioms total_nn
#print axioms rectangle
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
