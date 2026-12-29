import SignedFiveAverage
/-! Intersect any finite family of outgoing masks and allow distant marks in the fine field. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}

def testProduct (P : Fin m → Comparison.Test M) : Comparison.Test M where
  w V := ∏ j, (P j).w V
  meas := Finset.measurable_prod _ (fun j _ => (P j).meas)
  lo V := prod_nonneg (fun j _ => (P j).lo V)
  hi V := prod_le_one (fun j _ => (P j).lo V) (fun j _ => (P j).hi V)

lemma fixed_product (β : ℝ) (k : ℤ) (P : Fin m → Comparison.Test M)
    (A : Fin n → Field (Cells.fine l M) → ℂ) (W : Field M) :
    fixedRead β k (testProduct P) (productAt A) W =
      Torus.expectation β k (fun U => productAt A U *
        productAt (fun j => frozen l W (P j)) U) := by
  simp only [fixedRead,testProduct,productAt,frozen,Complex.ofReal_prod]

lemma bound_joint (q : WideProducts (spanFine l) β k (Cells.fine l M) (n+m) B)
    (a : ∀ j, Box (spanFine l) (shiftedTo (z j) (A j)))
    (d : ∀ j, Facial (y j) (P j)) (W : Field M) :
    ‖fixedRead β k (testProduct P) (productAt A) W‖ ≤ baseBound (n+m) B := by
  rw [fixed_product]
  exact q.two (y:=fun j => root l (y j)) a (fun j => (d j).frozen_box _ _)

lemma rare_joint (q : WideProducts (spanFine l) β k (Cells.fine l M) (n+m) B)
    (a : ∀ j, Box (spanFine l) (shiftedTo (z j) (A j)))
    (d : ∀ j, Facial (y j) (P j)) (p : Fin m)
    (g : 0 ≤ t) (e : Forces (y p) t (P p))
    (W : Field M) (h : quiet W (portion l*t)) :
    ‖fixedRead β k (testProduct P) (productAt A) W‖ ≤ jointPrice (n+m) B β (portion l*t) := by
  rw [fixed_product]
  exact q.second (y:=fun j => root l (y j)) a (fun j => (d j).frozen_box _ _) p
    (mul_nonneg (portion_pos l).le g) (e.frozen_rare g h)

end YMCS.Marked.Shell.LocalPhase
end
