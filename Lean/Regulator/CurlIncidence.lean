import CurlResponse


open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)


namespace Smoothing

namespace MatrixData

open YMCS.AnalyticHistory.Powers
namespace Frequency

open Schur.Window YMCS.FourierMinimum Axial
variable (x : Site (fine l M)) (y : Site M) (i j a k b : Axis)
    (p : Mode (fine l M)) (q : Mode M)

lemma reindex {V : Type} [AddCommMonoid V] (f : Face M → V) :
    ∑ v, f v = ∑ i, ∑ j, ∑ y, ∑ k, f (((y,i),k),j) := by
  simp only [Face,Ward.Link.Letter,Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma unit_kernel (o : Site M) (w : Site M) :
    (∑ z : Site M, q (-(z-o)) * (((Pi.single ((z+w,i),k) 1 : Row M) ((y,a),k)):ℂ)) =
      q (-(y-o)) * q w * Schur.Window.unit a i := by
  rw [sum_eq_single (y-w)]
  · rw [sub_add_cancel,show -(y-w-o) = -(y-o)+w by abel,q.map_add_eq_mul]
    by_cases t : i = a
    · subst i
      simp [Schur.Window.unit]
    simp [Schur.Window.unit,t,Ne.symm t]
  · intro z _ e
    have h : y ≠ z+w := fun d => e (eq_sub_of_add_eq d.symm)
    simp [h]
  simp

lemma row_wave (o : Site M) :
    (∑ z : Site M, q (-(z-o)) * (incidence (((z,i),k),j) ((y,a),k):ℂ)) =
      q (-(y-o))*wedge (Schur.k q) (Schur.Window.unit a) i j := by
  have s (d : Axis) := unit_kernel y d a k q o 0
  simp only [add_zero,q.map_zero_eq_one,mul_one] at s
  simp only [incidence,diff,curl,feet,AnalyticHistory.tail,AnalyticHistory.axis,
    AnalyticHistory.color,Pi.sub_apply,Pi.add_apply,Complex.ofReal_sub,Complex.ofReal_add,
    mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [s,unit_kernel,unit_kernel,s,wedge,Schur.k,diffSymbol,diffSymbol]
  ring

lemma other_color (o : Site M) (e : b ≠ k) :
    incidence (((o,i),k),j) ((y,a),b) = 0 := by
  simp [incidence,diff,curl,feet,AnalyticHistory.tail,AnalyticHistory.axis,AnalyticHistory.color,
    e]

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
