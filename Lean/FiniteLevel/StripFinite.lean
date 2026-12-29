import StripAverage
/-!
# A finite decoupling criterion for a bounded number of occupied dates
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}

def Good (N : Shape) (β : ℝ) (l m : ℕ) (δ : ℝ) : Prop :=
  ∀ L : History N, (dates L).card ≤ m → ‖correlation N β l L‖ < δ

def cap (D : ℝ) (l : ℕ) := 24 * Real.exp (Mirror.fee l D)
def target (δ C : ℝ) := (δ/2)^2 / C

theorem cost_all (u : Halving.ready N β) (p : Prices 1 D) (l j : ℕ) (L : History N) :
    ‖reading u.1 β l j L‖ ≤ cap D l := by
  have w := Mirror.fund p l u.2.2
  exact Seam.all_edges (seam u.1) j (by linarith [u.2.1])
    (Seam.prepared u.1 p u.2.1 w L) (Seam.rate_bound u.1 p u.2.1 w)

theorem small (u : Halving.ready (rect a b r r) β) (p : Prices 1 D) (l : ℕ)
    (g : EvenBox (rect a b r s)) (v : EvenBox (rect a b s s))
    (d : 0 < δ) (c : 0 < C) (w : weight β l a b r s ≤ C) (o : |offset a b r s l β| ≤ δ/2)
    (y : Seam.variance (rect a b r r) β l ≤ target δ C / 8)
    (z : 4*(target δ C+720*Real.exp (Mirror.fee l D)^2) < (r+1:ℝ)*(target δ C/2)) :
    ∃ j, ∀ L : History (rect a b r s), behind r L → ‖reading g β l j L‖ ≤ δ := by
  have q : 0 < target δ C := by unfold target; positivity
  obtain ⟨j,h,b,x⟩ := select u p l q y z
  have a := u.2.1
  have u' : 0 ≤ β := by linarith
  refine ⟨j,fun L hL => (history_bound u.1 g v h b u' l hL).trans ?_⟩
  refine (add_le_add (Real.sqrt_le_iff.mpr ⟨(half_pos d).le,?_⟩) o).trans_eq (add_halves δ)
  exact (mul_le_mul x w (weight_pos u' ..).le q.le).trans_eq (div_mul_cancel₀ _ c.ne')

theorem criterion (u : Halving.ready (rect a b r r) β) (p : Prices 1 D) (l m : ℕ)
    (g : Halving.ready (rect a b r s) β) (v : EvenBox (rect a b s s))
    (d : 0 < δ) (c : 0 < C) (w : weight β l a b r s ≤ C) (o : |offset a b r s l β| ≤ δ/2)
    (y : Seam.variance (rect a b r r) β l ≤ target δ C / 8)
    (z : 4*(target δ C+720*Real.exp (Mirror.fee l D)^2) < (r+1:ℝ)*(target δ C/2))
    (t : (m:ℝ)*(r+1:ℝ)*cap D l < (rect a b r s 2).val*δ) :
    Good (rect a b r s) β l m δ := by
  obtain ⟨j,h⟩ := small u p l g.1 v d c w o y z
  intro L a
  have f : 0 < cap D l := by unfold cap; positivity
  have i := price_bound g.1 β l j r L f.le d.le (cost_all g p l j) h
  have e := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show ((dates L).card:ℝ) ≤ m by exact_mod_cast a)
    (by positivity : 0 ≤ (r+1:ℝ))) f.le).trans_lt t
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*((rect _ _ r s 2).val:ℝ))).mp
  linarith only [i,e]

#print axioms cost_all
#print axioms small
#print axioms criterion

end YMCS.Marked.FiniteLevel.Flow.Strips
