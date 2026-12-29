import CloverShellStationBalance
/-! The compact Wilson faces bound the holonomy error of a centered gauge quadratically in the graph distance, also across periodic seams. -/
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
open YMCS.Ward.Path (offset close changes unchanged)
variable {o x y : Site M} {i : Axis}
open YMCS.Ward.Path (actualGrid locate)

abbrev separation (x o : Site M) := dist (locate x) (locate o)

lemma step_gap (x o : Site M) (i : Axis) :
    separation (x+Prediction.d M i) o ≤ separation x o + 1 :=
  (dist_triangle _ (locate x) _).trans
    ((add_le_add ((actualGrid M).hop x i) le_rfl).trans_eq (add_comm _ _))

def centeredFrame (V : Field M) (o : Site M) : Frames M :=
  fun x => (links V).along o (shortWord o x)

lemma short_error (h : close o x i) (f : flat r V) :
    op.d (centeredFrame V o x * V (x,i)) (centeredFrame V o (x+Prediction.d M i)) ≤
      (2*(separation x o + 1))^2 * √(2*r) := by
  let a := shortWord o x ++ [(i,false)]
  let b := shortWord o (x+Prediction.d M i)
  have same : (links V).endAt o a = (links V).endAt o b := by
    have z : (links V).endAt o a = (links V).endAt o (shortWord o x) + Prediction.d M i := by
      simp [a,Links.endAt,links,d,add_assoc]
    rw [z,short_end]
    exact (short_end _ _ _).symm
  have y := (links V).across op o a b (sqrt_nonneg _) same (short_balanced V h)
    (GaugeCover.square_cost V f _ _)
  have q : (links V).along o a = centeredFrame V o x * V (x,i) := by
    unfold a
    rw [Links.join,short_end,Links.along,Links.along,mul_one]
    rfl
  rw [q] at y
  refine y.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2)
    (sqrt_nonneg _))
  simp only [a,b,List.length_append,List.length_cons,List.length_nil,Nat.cast_add,
    Nat.cast_zero,Nat.cast_one,short_dist]
  unfold separation
  linarith only [show dist (locate (x+Prediction.d M i)) (locate o) ≤ dist (locate x) (locate o)+1
    from step_gap x o i]

end
end YMCS.Torus.Vacuum.Forest
