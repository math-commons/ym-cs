import DiskMove
/-!
# A closed formula for the sufficient input accuracy
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

def steps (R D : ℝ) := ⌈R*(D+2*R)⌉₊+1
def loss (K : ℕ) (D : ℝ) := (K+3:ℝ)^2+(K+3:ℝ)+D+2*((K:ℝ)+1)
def fee (R D : ℝ) := priceAt (steps R D) (loss (steps R D) D) 0

lemma fit (a : 1 < R) (d : 0 ≤ D) :
    Budget R D (steps R D) (loss (steps R D) D) := by
  refine ⟨a.le,Nat.succ_pos _,?_,?_,?_⟩
  · unfold steps
    push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  · unfold loss
    linarith [Nat.cast_nonneg (α:=ℝ) (steps R D)]
  unfold loss
  nlinarith [Nat.cast_nonneg (α:=ℝ) (steps R D)]

lemma fee_pos (R : ℝ) (a : 0 ≤ D) : 0 < fee R D := by
  unfold fee priceAt loss steps
  positivity

variable {F : ℝ → ℝ → ℝ}
theorem Cross.extend (v : Cross F) (a : 1 < R) (b : 1/2 ≤ s) (c : s ≤ 3/4)
    (d : 0 ≤ D) (q : curve F r s (1/2) ≤ exp (-fee R D))
    (i : 1 ≤ x) (j : 4*x ≤ R) : curve F r (s+1/4) x ≤ exp (-D) :=
  v.move a b c (fit a d) q i j

#print axioms fit
#print axioms fee_pos
#print axioms Cross.extend

end YMCS.Marked.FiniteLevel.ThinDisk
