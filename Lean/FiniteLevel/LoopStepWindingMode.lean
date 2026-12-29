import SchurUnique
import RefPositive
/-!
# The actual four-offset linear predictor kills every nonconstant alias over zero
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Winding
open YMCS.TreeQuotient YMCS.Torus.Cells YMCS.Torus.Schur
variable {l : ℕ+} {M : Shape}

lemma kill {p : Mode (fine l M)} (h : foldMode l M p = 0) (v : p ≠ 0) (i : Axis) :
    symbol l M p i = 0 := by
  obtain ⟨j,a⟩ : ∃ j, p (Prediction.d (fine l M) j) ≠ 1 := by
    by_contra! b
    exact v (mode_ext (fun j => by simp [freq,b]))
  let z := p (Prediction.d (fine l M) j)
  have t : z ^ l.val = 1 := by
    rw [← folded,h]
    rfl
  have g : (wave p).R l.val (Prediction.d (fine l M) j) = 0 := by
    rw [Wave.R,Fin.sum_univ_eq_sum_range]
    have y : ∑ b ∈ range l.val, z ^ b = 0 :=
      (mul_eq_zero.mp ((geom_sum_mul z l.val).trans (by rw [t,sub_self]))).resolve_right
        (sub_ne_zero.mpr a)
    change (∑ b ∈ range l.val, z ^ b) / _ = _
    rw [y,zero_div]
  have c : (wave p).A l.val (Prediction.d (fine l M)) = 0 := by
    rw [Wave.A,prod_eq_zero (mem_univ j) (by rw [g,zero_mul])]
    norm_num
  rw [symbol,Cells.factor,c,mul_zero,zero_div]

lemma mode (u : Angle (fine l M)) (β : ℝ) (i : Axis) :
    Cells.normalized (β/l.val) ((grid l M).full u) 0 i =
      (l.val:ℂ)⁻¹ * Cells.normalized β u 0 i := by
  have mem : (0 : Mode (fine l M)) ∈ fiber l (0 : Mode M) :=
    mem_filter.mpr ⟨mem_univ _,fold_zero l M⟩
  rw [zero_read,sum_eq_single_of_mem _ mem,symbol_zero]
  intro p hp b
  rw [kill (mem_filter.mp hp).2 b,zero_mul]

end Winding

end Step

#print axioms Step.Winding.kill
#print axioms Step.Winding.mode

end YMCS.Torus.WilsonLoop.Time
