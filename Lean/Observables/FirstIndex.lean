import FirstMatrix

/-!
# Finite lists of sensors with arbitrary finite index sets
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.First
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YM.Next.Free (crossW motion motion_walk motion_zero knock_entry)
variable {β τ μ D : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {h : Fits M n} {A : Matrix (Body 1 (n*l)) (Body 1 n) ℝ}
    {R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ}
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
variable {k : ℤ} {p : Setup l τ k} {B : Branch l M β τ F}
    {L : AngleSlot M → AngleSlot (fine l M) → ℝ}
    {u i j : Axis} {x : Site (fine l M)} {a b : Color}


variable {ι : Type} [Fintype ι]

def bundle (s : ι → Sensor M) (w : ι → ℂ) : Coefficients M where
  count := Fintype.card ι
  index := s ∘ (Fintype.equivFin ι).symm
  weight := w ∘ (Fintype.equivFin ι).symm

lemma bundle_size (p : Setup l τ k) (x : Site M) (s : ι → Sensor M) (w : ι → ℂ) :
    (bundle s w).size p x = ∑ i, ‖w i‖ * Real.exp (p.s₂.r * dist (locate x) (locate (s i).base)) :=
  Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ (fun _ => rfl)

lemma bundle_symbol (p : Setup l τ k) (v : AngleSlot M → ℝ) (s : ι → Sensor M) (w : ι → ℂ) :
    (bundle s w).symbol p v = ∑ i, w i * (s i).linear p v :=
  Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ (fun _ => rfl)

lemma mass_le_size (p : Setup l τ k) (x : Site M) (r : Coefficients M) :
    ∑ i, ‖r.weight i‖ ≤ r.size p x := by
  apply sum_le_sum
  intro i _
  exact le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg p.s₂.disk.data.pos.le dist_nonneg))

lemma parent_price (p : Setup l τ k) (hr : p.s₂.r ≤ μ)
    (x : Site (fine l M)) (y : Site M) :
    Real.exp (p.s₂.r * dist (locate (parent l M x)) (locate y)) ≤
      moveFactor p * Powers.penalty μ l x y := by
  rw [moveFactor,Powers.penalty,← Real.exp_add,Real.exp_le_exp,
    ← (Ward.Path.isometry l M).dist_eq (locate (parent l M x)) (locate y)]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((dist_triangle _ (unitAt l.val x) _).trans (add_le_add_left (distance_corner l x) _))
    p.s₂.disk.data.pos.le) ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr dist_nonneg)

lemma parent_sum (p : Setup l τ k) (hr : p.s₂.r ≤ μ)
    (x : Site (fine l M)) (y : ι → Site M) (a : ι → ℝ) :
    ∑ z, |a z| * Real.exp (p.s₂.r * dist (locate (parent l M x)) (locate (y z))) ≤
      moveFactor p * carries μ l x y a := by
  rw [carries,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm (moveFactor p)]
  exact mul_le_mul_of_nonneg_left (parent_price p hr x _) (abs_nonneg _)

#print axioms bundle_size
#print axioms bundle_symbol
#print axioms mass_le_size
#print axioms parent_price
#print axioms parent_sum

end YMCS.Descent.First
