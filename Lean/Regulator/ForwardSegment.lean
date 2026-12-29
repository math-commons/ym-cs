import ForwardWords
import ForwardMean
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

variable (U : Field (fine l M))

def straight (l : ℕ+) (M : Shape) (U : Field (fine l M)) : Field M :=
  fun e => (links U).along (Cells.start l e.1) (segment e.2 l.val)

lemma segment_end (x : Site M) (i : Axis) :
    (links U).endAt (Cells.start l x) (segment i l.val) = Cells.start l (step x i) := by
  exact (congrArg (fun z => Cells.start l x + z)
    (YMCS.TreeQuotient.length (d (fine l M)) i l.val)).trans (aligned x i).symm

theorem straight_face (h : flat r U) (x : Site M) (i j : Axis) :
    op.d (face (straight l M U) x i j) 1 ≤ (4*(l.val:ℝ))^2 * √(2*r) := by
  change ‖(face (straight l M U) x i j).val - 1‖ ≤ _
  rw [← forward_face]
  have m := permute_paths U (Cells.start l x)
    (List.perm_append_comm (l₁ := segment i l.val) (l₂ := segment j l.val)) h
  rw [Links.join,Links.join,segment_end,segment_end] at m
  refine m.trans_eq ?_
  simp only [List.length_append,YMCS.TreeQuotient.segment,List.length_replicate,Nat.cast_add]
  ring

def legPrice (l : ℕ+) (r : ℝ) := (14*(l.val:ℝ))^2 * √(2*r)

theorem prediction_segment (h : flat r U) (e : Site M × Axis) :
    op.d (Vacuum.predict l M U e) (straight l M U e) ≤ 2*legPrice l r := by
  let f (z : Seeds l) := (links U).along (Cells.start l e.1) (staple l e.2 z)
  have a (z : Seeds l) : op.d (f z) (straight l M U e) ≤ legPrice l r := by
    refine (path_detour U (Cells.start l e.1) (walks l z) (segment e.2 l.val) h).trans ?_
    have b : ((walks l z).length:ℝ) ≤ 6*(l.val:ℝ) := by
      exact_mod_cast (YMCS.MeanSeries.walk_length l z).trans (by omega :
        6*(l.val-1) ≤ 6*l.val)
    simp only [legPrice,YMCS.TreeQuotient.segment,List.length_replicate]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (sqrt_nonneg _)
  exact (project_or_straight _ _ _ rfl).trans
    (mul_le_mul_of_nonneg_left (average_straight _ f a) (by norm_num))

end
end YMCS.Torus.Vacuum.Forest
