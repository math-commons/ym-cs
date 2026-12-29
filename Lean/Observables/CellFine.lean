import CellReach

/-!
# The inverse cube bound transported to a common parent anchor
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Stokes
open Torus Torus.Cells TreeQuotient Finset
open scoped Classical
variable {X : Type} [AddCommGroup X] {M : Shape} {l : ℕ+}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
variable {β τ : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {C : Schur.Cov (fine l M)}

open Schur.Window
variable (D : Schur.Cov M)

open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
open YMCS.Descent.First
variable {k : ℤ} {p : Setup l τ k} {y : Site M}
    {a b : Row M} {q r : ℝ} {N : Shape}

variable {γ J μ K : ℝ}

variable {B : Branch l M β τ F} {x : Site (fine l M)}


lemma nearby (hr : p.s₂.r ≤ μ) (hr₁ : p.s₂.r ≤ 1)
    (b : dist (locate x) (locate (Cells.start l y)) ≤ 8*l.val) (z : Site M) :
    pointCost p y z ≤ Real.exp 8 * Powers.penalty μ l x z := by
  have e : dist (unitAt l.val (Cells.start l y)) (unitAt l.val x) ≤ 8 := by
    rw [unitAt,unitAt,Ward.Path.scaled (by positivity),dist_comm,
      inv_mul_le_iff₀ (by positivity),mul_comm]
    exact b
  rw [pointCost,Powers.penalty,← Real.exp_add,Real.exp_le_exp,
    ← (Ward.Path.isometry l M).dist_eq (locate y) (locate z)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (dist_triangle _ (unitAt l.val x) _) p.s₂.disk.data.pos.le) ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul hr₁ e dist_nonneg zero_le_one).trans_eq (one_mul 8))
    (mul_le_mul_of_nonneg_right hr dist_nonneg)

def fineAt (B : Branch l M β τ F) (i j e : Axis) (z : Site (fine l M)) :=
  diff (unrotated B) (((z,i),e),j)

def unitFee (l : ℕ+) (K : ℝ) := Real.exp 8 * (K / (l.val:ℝ)^3)

lemma paid_step (h : DifferenceExtension B μ K) (hr : p.s₂.r ≤ μ) (hr₁ : p.s₂.r ≤ 1)
    (b : dist (locate x) (locate (Cells.start l y)) ≤ 8*l.val) (i j e u : Axis) :
    Paid p y (fineAt B i j e (x+Prediction.d _ u) - fineAt B i j e x) (unitFee l K) := by
  obtain ⟨a,w,t⟩ := h u (((x,i),e),j)
  change Paid p y (measured B u (((x,i),e),j)) _
  rw [w]
  have s := paid_sum (p := p) (y := y) univ (fun z => a z • rising u z)
    (fun z => |a z| * pointCost p y (feet z)) (fun z _ => (elementary p y u z).scale _)
  refine s.mono (le_trans ?_ (mul_le_mul_of_nonneg_left t (Real.exp_pos 8).le))
  rw [carries,mul_sum]
  apply sum_le_sum
  intro z _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (nearby hr hr₁ b (feet z)) (abs_nonneg _)

lemma paid_radius (h : DifferenceExtension B μ K) (hk : 0 < K) (hr : p.s₂.r ≤ μ)
    (hr₁ : p.s₂.r ≤ 1) (hq : q ≤ 8)
    (b : dist (locate x) (locate (Cells.start l y)) ≤ q*l.val) (i j e : Axis) :
    Paid p y (fineAt B i j e x - fineAt B i j e (Cells.start l y)) (q*l.val*unitFee l K) := by
  refine Paid.mono (paid_path _ _ _ ?_) (mul_le_mul_of_nonneg_right b ?_)
  · intro z u v
    exact paid_step h hr hr₁ (v.trans (b.trans (mul_le_mul_of_nonneg_right hq
      (by positivity)))) i j e u
  unfold unitFee
  positivity

theorem paid_square (h : DifferenceExtension B μ K) (hk : 0 < K) (hr : p.s₂.r ≤ μ)
    (hr₁ : p.s₂.r ≤ 1) (x : Site (fine l M)) (i j e : Axis) (v : Seeds l)
    {m n : ℕ} (hm : m ∈ range l.val) (hn : n ∈ range l.val) :
    Paid p (parent l M x) (fineAt B i j e x -
      fineAt B i j e (location (parent l M x) i j v m n))
        (11*l.val*unitFee l K) := by
  have t := paid_radius h hk hr hr₁ (by norm_num : (3:ℝ) ≤ 8) (cell_reach x) i j e
  have w := paid_radius h hk hr hr₁ le_rfl (square_reach (parent l M x) i j v hm hn) i j e
  have a := t.sub w
  rw [sub_sub_sub_cancel_right] at a
  exact a.mono (by linarith)

#print axioms nearby
#print axioms paid_step
#print axioms paid_radius
#print axioms paid_square

end YMCS.Descent.Stokes
