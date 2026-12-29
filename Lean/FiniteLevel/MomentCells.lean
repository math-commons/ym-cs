import AxisGate
import MeanReroute
/-!
# Nonnegative products of affine Wilson traces forming a partition of unity
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice
open Plane CapSignal SiteCut.MomentCap
open Torus.WilsonLoop (Spatial)
variable {n m j l r k : ℕ}


variable {N : Shape}

def plus (C : Spatial N) (X : Links N) := (1 + (C.eval X).re)/2

lemma range_plus (C : Spatial N) (X : Links N) : plus C X ∈ Set.Icc (0:ℝ) 1 := by
  have e : |(C.eval X).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (C.bound _)
  unfold plus
  obtain ⟨a,b⟩ := abs_le.mp e
  constructor <;> linarith

lemma plus_cont (C : Spatial N) : Continuous (plus C) :=
  (continuous_const.add (Complex.continuous_re.comp C.cont)).div_const _

def cell (C : Fin k → Spatial N) (S : Finset (Fin k)) (X : Links N) :=
  (∏ i ∈ S, plus (C i) X) * ∏ i ∈ univ \ S, (1 - plus (C i) X)

lemma cell_cont (C : Fin k → Spatial N) (S : Finset (Fin k)) :
    Continuous (cell C S) :=
  (continuous_finsetProd _ (fun i _ => plus_cont (C i))).mul
    (continuous_finsetProd _ (fun i _ => continuous_const.sub (plus_cont (C i))))

lemma cell_nn (C : Fin k → Spatial N) (S : Finset (Fin k)) (X : Links N) :
    0 ≤ cell C S X :=
  mul_nonneg (prod_nonneg fun _ _ => (range_plus _ _).1)
    (prod_nonneg fun _ _ => sub_nonneg.mpr (range_plus _ _).2)

lemma partition (C : Fin k → Spatial N) (X : Links N) :
    ∑ S ∈ (univ : Finset (Fin k)).powerset, cell C S X = 1 := by
  have e := prod_add (s:=univ) (fun i => plus (C i) X) (fun i => 1 - plus (C i) X)
  simp only [add_sub_cancel,prod_const_one] at e
  exact e.symm

#print axioms range_plus
#print axioms plus_cont
#print axioms cell_cont
#print axioms cell_nn
#print axioms partition

end YMCS.Marked.FiniteLevel.FiveBox.Wall.WilsonTest
