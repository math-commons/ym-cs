import CutLengthDisk
/-!
# Pairing two neighboring temporal scales at the longer radius
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}

def span (c : ℝ) (n m j : ℕ) (x : ℝ) :=
  widthAt (unitBox n m j 2) (base j*x) c

lemma span_eq (c : ℝ) (n m j : ℕ) (x : ℝ) :
    span c n m j x = base j * (x * Micro.unit c / size n m j) := by
  rw [span,widthAt,show BulkFree.volume (unitBox n m j 2) = 2 * size n m j from
    copies (regularGrid m) n (j+1),Micro.unit]
  ring

lemma half_bound (u : ready N β) (p : Prices 1 D) (k : ℤ)
    (a : ‖z‖ ≤ widthAt N β (Mirror.fee k D)) :
    ‖Micro.jump N k β z‖ ≤ 1/2 := by
  rw [widthAt,← Micro.price_id] at a
  exact free_bound u.1 u.2.1 p (Mirror.fund p k u.2.2) a

theorem pair_disk (k : ℤ) (u : ready (unitBox n m j 1) (base j*x))
    (v : ready (unitBox n m j 2) (base j*x)) (p : Prices 1 D) :
    Micro.Disk (Micro.change k n m j x) (span (Mirror.fee k D) n m j x) := by
  have g := regular u p k
  have h := regular v p k
  have w : span (Mirror.fee k D) n m j x ≤ widthAt (unitBox n m j 1) (base j*x)
      (Mirror.fee k D) := by
    rw [twice,span]
    linarith only [h.pos]
  refine ⟨h.pos,fun z e =>
    ((g.smooth _ (e.trans w)).const_mul 2).sub (h.smooth _ e),fun z e => ?_⟩
  rw [Micro.change]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [half_bound u p k (e.trans w),half_bound v p k e]

theorem pair_index (k : ℤ) (u : ready (unitBox n m j 1) (base j*x))
    (v : ready (unitBox n m j 2) (base j*x)) (p : Prices 1 D) (d : ℕ) :
    Micro.coef (Micro.change k n m j x) (span (Mirror.fee k D) n m j x) d =
      2 / (2:ℂ)^d * indexAt (unitBox n m j 1) k (base j*x) (Mirror.fee k D) d -
        indexAt (unitBox n m j 2) k (base j*x) (Mirror.fee k D) d := by
  have g := regular u p k
  rw [twice] at g
  rw [indexAt,indexAt,twice]
  exact Disk_sub g (regular v p k) d

#print axioms span_eq
#print axioms half_bound
#print axioms pair_disk
#print axioms pair_index

end Halving

end YMCS.Marked.FiniteLevel.Flow
