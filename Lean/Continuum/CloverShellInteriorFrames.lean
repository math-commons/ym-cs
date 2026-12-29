import CloverShellInteriorGeometric
/-! Extend each coarse frame across the actual fine block trees. The new fine links are close to the spread in these very frames. -/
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
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)
variable {U : Field (fine l M)} {V : Field M} {δ ε : ℝ}

def carryFrame (g : Frames M) (U : Field (fine l M)) : Frames (fine l M) :=
  expand l M g * frame l M U

lemma carryFrame_rotate (g : Frames M) (U : Field (fine l M)) :
    rotate (carryFrame g U) U = rotate (expand l M g) (project l M U) := by
  funext i
  simp only [rotate,carryFrame,project,Pi.mul_apply,_root_.mul_inv_rev,mul_assoc]

lemma carryFrame_tree (g : Frames M) (U : Field (fine l M)) : OnTree l M (rotate (carryFrame g U) U) := by
  rw [carryFrame_rotate]
  exact rotate_tree (on_project l M U) g

lemma carryFrame_spread (g : Frames M) (e : (coreCut l M B).accept U V ≠ 0) (i) :
    op.d (rotate (carryFrame g U) U i) (spread l (rotate g V) i) ≤
      freeLimit l (radius B) (radius B) := by
  rw [carryFrame_rotate,spread_covariant,frame_d]
  obtain ⟨u,_,v⟩ := inside_core e
  exact v.projected u i

def slack (l : ℕ+) (s B : ℝ) := s - 2*freeLimit l (radius B) (radius B)

lemma carryFrame_small (hl : 32 ≤ l.val) (h : (l.val:ℝ) ≤ B)
    (g : Frames M) (b : 0 < slack l s B) (v : Small (slack l s B) (rotate g V))
    (e : (coreCut l M B).accept U V ≠ 0) :
    0 < slack l s (l.val*B) ∧ Small (slack l s (l.val*B)) (rotate (carryFrame g U) U) := by
  have j : 1 < B := lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < l.val)) h
  have p := free_pos l j
  have a : freeLimit l (radius B) (radius B) + slack l s B ≤ slack l s (l.val*B) := by
    unfold slack
    linarith only [free_half hl h]
  rw [carryFrame_rotate]
  obtain ⟨u,_,z⟩ := inside_core e
  exact ⟨(add_pos p b).trans_le a,small_mono (z.frame_small u g b v) a⟩

end
end YMCS.Torus.Vacuum.Forest
