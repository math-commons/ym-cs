import CurlFiber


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

include old in
theorem response (ht : 0 < τ) :
    (l.val:ℝ)^2 * diff (unrotated B) (((x,i),k),j) ((y,a),b) =
      if b = k then (rowCoef (y-parent l M x) (amplitude l τ C x i j a)).re else 0 := by
  have z := Axial.actual B old k ht (assemble M (Pi.single ((y,a),b) 1))
  rw [test_probe y a k b] at z
  have g := (tower_properties (data old).2.1).1
  have d₁ (p : Mode (fine l M)) := mode_formula y i j a p ht g
    (Complex.ofReal (if b = k then 1 else 0)) (focus B k ((y,a),b)) z
  let u : Angle (fine l M) :=
    fun z _ => TreeQuotient.curl (d _) (focus B k ((y,a),b)) z i j
  have c (p : Mode (fine l M)) := scale_remove y i j a p (Schur.history g).1 _ u (d₁ p)
  have w := congrArg Complex.re (reconstruct x y i j a u _ c)
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at w
  simp only [u,TreeQuotient.curl,Complex.sub_re,Complex.add_re,component_read] at w
  change (l.val:ℝ)^2 * (fieldAt B k x i ((y,a),b) + fieldAt B k (x+d _ i) j ((y,a),b) -
    fieldAt B k (x+d _ j) i ((y,a),b) - fieldAt B k x j ((y,a),b)) = _
  rw [w]
  split <;> simp

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
