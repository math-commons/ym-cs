import LevelPairedBill
/-!
# Fixed-stop signed comparisons and exterior bounds for any depth
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal

open SiteCut (Place)
variable {l : ℕ+} {M : Shape} {β r q a s p α t δ w : ℝ}
variable {P : Plan l 1} {m n : ℕ} {k : ℕ} {D θ σ : ℝ} {g : Grid D θ k l.val} {R : Shape3} {d b : ℝ}
  {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M} {I : Laws M}

variable {V c B : ℝ} {j : ℕ}

def ComparedAt (l : ℕ+) (k : ℕ) (n : ℕ) (M : Shape) (β c r s b d : ℝ) (I : Laws M) :=
  let X := observed l 1 (↑(2*k:ℕ)) n β M
  let T := (origin l n M β (↑(2*k:ℕ))).mass
  b + d ≤ decay c β * T ∧
    outside r X ≤ decay (2*c) β * T ∧ outside r I ≤ decay (2*c) β * T ∧
    ‖asDensity X - asDensity (capLaw s I)‖ ≤ decay c β * T ∧
    ‖asDensity X - asDensity I‖ ≤ 2*decay c β * T

theorem History.absolute (hl : 2 ≤ l.val) (plan : PairRate l k m r V B c) (rs : r ≤ s)
    (h : History P a δ p w s r (↑(2*k:ℕ)) n M β C A₀ G I b d)
    (z : MeshBound m V B M β) : ComparedAt l k n M β c r s b d I := by
  have e := h.bill hl plan rs z
  have y := plan.tail z n I h.major
  have full := plan.tail z n _ (full_major l n M k β)
  refine ⟨e,full,y,h.compare.trans e,?_⟩
  have u := (outside_mono rs I).trans y
  have nn : 0 ≤ (origin l n M β (↑(2*k:ℕ))).mass := integral_nonneg fun _ => norm_nonneg _
  have fee := u.trans (mul_le_mul_of_nonneg_right
    (decay_weaker (by linarith only [plan.pos]) h.endpoints.2.2.le) nn)
  unfold outside at fee
  rw [norm_sub_rev] at fee
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (h.compare.trans e) fee).trans_eq (by ring))

#print axioms History.absolute

end YMCS.Level.PureGuard
