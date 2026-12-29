import DiskRank
/-!
# One explicit integer aspect for both thermal comparisons
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open FiveBox FiveBox.CapSignal
variable {l : ℕ}

def index (r : ℕ) := ⌈2*((r:ℝ)+1)*depth r⌉₊+1
def testPrice (r : ℕ) : ℝ := (r:ℝ)+1/2
def pinned (l r n : ℕ) := ∃ m : ℕ, ∃ᶠ j in atTop, Wall.wins l n m j (1/testPrice r)

lemma index_pos (r : ℕ) : 0 < index r := Nat.succ_pos _
lemma testPrice_pos (r : ℕ) : 0 < testPrice r := by unfold testPrice; positivity

lemma common_cap (w : index r ≤ n) :
    testPrice r ≤ wallCap r n ∧ wallCap r n ≤ panelCap r n := by
  have j : 2*((r:ℝ)+1)*depth r ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans w))
  have c : ((r:ℝ)+1)*(depth r * aspect n) ≤ 1/2 := by
    rw [aspect,mul_one_div,← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < n+1)]
    linarith
  have a := mul_nonneg (depth_nn r) (aspect_pos n).le
  have b : depth r * aspect n ≤ 1 :=
    (le_mul_of_one_le_left a (by simp : (1:ℝ) ≤ r+1)).trans (c.trans (by norm_num))
  refine ⟨by unfold testPrice wallCap; linarith,?_⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_of_le_one a b
    (by decide : (2:ℕ) ≠ 0)) _) (by positivity)

theorem selected (o : 0 < r) (h : index r ≤ n) :
    passes l n (testPrice r) ↔ ThermalBound.Scalar l r :=
  panel_iff o ((index_pos r).trans_le h) (by unfold testPrice; linarith)
    ((common_cap h).1.trans (common_cap h).2)

theorem selected_wall (o : 0 < r) (h : index r ≤ n) :
    pinned l r n ↔ ThermalBound.Scalar l r := by
  have i := (index_pos r).trans_le h
  have p := testPrice_pos r
  constructor
  · rintro ⟨m,w⟩
    apply wall o i (one_div_pos.mpr p) _ w
    rw [one_div,inv_mul_eq_div,le_div_iff₀ p,one_mul]
    exact (common_cap h).1
  intro s
  obtain ⟨m,z⟩ := (late_bound s (show (r:ℝ) < r+1/4 by linarith) (n:=n) (thin i)).exists
  have b : 1/testPrice r*((r:ℝ)+1/4) < 1 := by
    rw [one_div,inv_mul_eq_div,div_lt_one p]
    unfold testPrice
    linarith
  exact ⟨m,((z.and (part_positive _ (grid_even m) l n 2)).mono
    fun _ t => Wall.bound_win_below (one_div_pos.mpr p) b t.1 t.2).frequently⟩

#print axioms index_pos
#print axioms testPrice_pos
#print axioms common_cap
#print axioms selected
#print axioms selected_wall

end YMCS.Marked.FiniteLevel.ThinDisk
