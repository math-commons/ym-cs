import MomentResidual
/-!
# The complete degree-two obstruction for a single loop on one mesh
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice
open Plane CapSignal SiteCut.MomentCap
open Torus.WilsonLoop (Spatial)
open ThinDisk
variable {n m j l r : ℕ}

def compatible (l r n m j : ℕ) (C : Spatial (spatial n m j)) :=
  feasible (reading l r n m j (fun _ => 1)) (reading l r n m j (fun X => (C.eval X).re))
    (reading l r n m j (fun X => (C.eval X).re ^ 2))

variable (C : Spatial (spatial n m j))

lemma compatible_iff (l r n m j : ℕ) (D : Spatial (spatial n m j)) :
    compatible l r n m j D ↔ ∀ x y z, valid x y z →
    0 ≤ reading l r n m j (fun X => x + y*(D.eval X).re + z*(D.eval X).re ^ 2) := by
  have hf : Continuous (fun X => (D.eval X).re) := Complex.continuous_re.comp D.cont
  simp only [compatible,feasible_iff,reading_poly l r hf]

theorem of_failure (v : ¬ wins l n m j (1/testPrice r)) : compatible l r n m j C := by
  apply (compatible_iff _ _ _ _ _ _).mpr
  intro x y z h
  apply integral_nonneg
  intro X
  exact mul_nonneg (h (C.eval X).re ((Complex.abs_re_le_norm _).trans (C.bound _)))
    (sub_nonneg.mpr (le_of_not_gt fun g => v ⟨X,g⟩))

theorem no_quadratic (o : 0 < r) (h : index r ≤ n) (v : ¬ ThermalBound.Scalar l r) (m : ℕ) :
    ∀ᶠ j in atTop, ∀ D, compatible l r n m j D := by
  filter_upwards [ThinDisk.barrier o h v m] with j g D using of_failure D g.2

lemma incompatible (v : pairBound l n m j ((r:ℝ)+1/4))
    (a : 0 < CapSignal.part (regularGrid m) l n 2 j) :
    ¬ compatible l r n m j C := by
  intro w
  have q := w.1.trans w.2.1
  rw [reading_one] at q
  have g := surplus v a
  linarith only [a,g,mul_nonneg (testPrice_pos r).le q]

#print axioms compatible_iff
#print axioms of_failure
#print axioms no_quadratic
#print axioms incompatible

end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
