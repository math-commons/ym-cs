import SingleWindow
/-!
# A certified three-reading test in volume-independent variables
The thermal normalization makes the first two sums equal.
The smallness requirement only charges their difference from the third.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

def readings (F : Logs) (m : ℕ) := F (m,4,4)
def count (F : Logs) := exp (headLog (readings F))
def excess (F : Logs) := count F * (exp (bend (readings F))-1)
def slope (F : Logs) := (readings F 2 - readings F 1) / 16

structure Test (F : Logs) (r : ℕ) : Prop where
  cap : count F ≤ r+1/8
  small : 5*excess F ≤ window r

variable {F : Logs} {r l j : ℕ} {B : Schedule}

lemma window_pos (r : ℕ) : 0 < window r := by
  have := p_pos r
  unfold window allowance
  positivity

lemma window_small (r : ℕ) : window r ≤ 1/16 := by
  have v := (choices (le_refl r)).first
  unfold window
  linarith only [v.unit]

lemma Test.integer (u : Test F r) (h : Samples (readings F)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ r ∧ |count F - d| ≤ window r ∧
      |count F * exp (bend (readings F)) - d| ≤ window r := by
  obtain ⟨_,s⟩ := h.normal
  obtain ⟨d,_,a⟩ := s.count
  change |(d:ℝ) - count F| ≤ 4*excess F at a
  have n : 0 ≤ excess F := by linarith only [a,abs_nonneg ((d:ℝ)-count F)]
  have q := abs_le.mp a
  have b := u.small
  have t := window_small r
  have g : 1 ≤ count F := s.one_le
  have p : (0:ℝ) < d := by linarith only [g,q,n,b,t]
  have z : (d:ℝ) < r+1 := by linarith only [u.cap,q,n,b,t]
  refine ⟨d,Nat.cast_pos.mp p,Nat.le_of_lt_succ (by exact_mod_cast z),?_,?_⟩
  · rw [abs_sub_comm]
    linarith only [a,n,b]
  unfold excess at b n q
  exact abs_le.mpr ⟨by linarith only [q,b,n],by linarith only [q,b,n]⟩

lemma Test.matched (u : Test (B.logs l j) r) :
    ∃ d : ℕ, 0 < d ∧ d ≤ r ∧
      ThreeNear (origin (B.signedGrid l j (slope (B.logs l j))) (B.count j)) d (window r) := by
  obtain ⟨d,p,z,w,v⟩ := u.integer (B.samples l j 4 4)
  let F := B.logs l j
  have eq (t : ℕ) (a : 0 < t) :
      origin (B.signedGrid l j (slope F)) (B.count j) t =
      exp (readings F t - t * (readings F 2 - readings F 1)) := by
    unfold origin
    rw [B.sample_grid l j _ a (by decide) (by decide)]
    congr 1
    change readings F t - slope F * vol (t,4,4) = _
    norm_num [slope,vol]
    ring
  refine ⟨d,p,z,?_,?_,?_⟩
  · rw [eq 1 (by decide),show readings F 1 - ↑(1:ℕ) * (readings F 2 - readings F 1) =
      headLog (readings F) by unfold headLog; push_cast; ring]
    exact w
  · rw [eq 2 (by decide),show readings F 2 - ↑(2:ℕ) * (readings F 2 - readings F 1) =
      headLog (readings F) by unfold headLog; push_cast; ring]
    exact w
  rw [eq 3 (by decide),show readings F 3 - ↑(3:ℕ) * (readings F 2 - readings F 1) =
    headLog (readings F) + bend (readings F) by unfold headLog bend; push_cast; ring,exp_add]
  exact v

end SingleCut

#print axioms SingleCut.window_pos
#print axioms SingleCut.window_small
#print axioms SingleCut.Test.integer
#print axioms SingleCut.Test.matched

end FiveBox
end YMCS.Marked.FiniteLevel
