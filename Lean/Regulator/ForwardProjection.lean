import ForwardTree
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open YMCS.TreeQuotient (segment rev)
open ScoreRows.Propagation.Assembly.Moving.Retained
variable (U : Field (fine l M)) (x : Site (fine l M)) (i : Axis)

def treeLimit (l : ℕ+) (r : ℝ) := (8*(l.val:ℝ))^2 * √(2*r)

theorem tree_transport (h : flat r U) :
    op.d (project l M U (x,i)) (spread l (straight l M U) (x,i)) ≤ treeLimit l r := by
  let a := residue l M x
  have z := permute_paths U (Cells.start l (parent l M x)) (path_perm a i) h
  unfold a at z
  rw [tree_edge,tree_other] at z
  have y : op.d (project l M U (x,i)) (spread l (straight l M U) (x,i)) =
      op.d (frame l M U x * U (x,i)) (spread l (straight l M U) (x,i) *
        frame l M U (Torus.step x i)) := by
    rw [← op.right (frame l M U (Torus.step x i)),project,rotate,mul_assoc,
      inv_mul_cancel,mul_one]
  rw [y]
  refine z.trans ?_
  have b := (leg_short a)
  have t : (leg a ++ [(i,false)]).length ≤ 4*l.val := by
    rw [List.length_append,List.length_singleton]
    exact (Nat.add_le_add b (show 1 ≤ l.val from l.property)).trans_eq (by ring)
  rw [← (path_perm a i).length_eq]
  have d : ((leg a ++ [(i,false)]).length:ℝ) ≤ 4*l.val := by exact_mod_cast t
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by change ((leg a ++ [(i,false)]).length:ℝ) + _ ≤ _; unfold a at *; linarith) 2)
    (sqrt_nonneg _)

variable {U} {V : Field M}

def freeLimit (l : ℕ+) (r ρ : ℝ) := treeLimit l r + mismatchLimit l r ρ

theorem LowNoise.projected (n : LowNoise U V ρ) (h : flat r U) (e : Site (fine l M) × Axis) :
    op.d (project l M U e) (spread l V e) ≤ freeLimit l r ρ := by
  refine (op.triangle _ (spread l (Forest.straight l M U) e) _).trans
    (add_le_add (tree_transport U e.1 e.2 h) ?_)
  simp only [spread]
  split
  · exact (norm_sub_rev _ _).trans_le (n.straight h _)
  · rw [op.zero]
    unfold mismatchLimit legPrice
    positivity

theorem LowNoise.frame_small (n : LowNoise U V ρ) (h : flat r U)
    (g : Frames M) (b : 0 < s) (v : Small s (rotate g V)) :
    Small (freeLimit l r ρ + s) (rotate (expand l M g) (project l M U)) := by
  intro e
  refine (op.triangle _ (spread l (rotate g V) e) _).trans_lt
    (add_lt_add_of_le_of_lt ?_ ?_)
  · rw [spread_covariant,frame_d]
    exact n.projected h e
  · simp only [spread]
    split
    · exact v _
    · rwa [op.zero]

end
end YMCS.Torus.Vacuum.Forest
