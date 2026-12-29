import ReferenceCurl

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

variable (P₁ : Potential l M) (S : EdgeRows l M)
    (q : Representative B P₁ S r c)

open Conversion

open YMCS.AnalyticHistory.Powers
variable {N : Shape}


def unrotated (B : Branch l M β τ A) (i : AngleSlot (fine l M)) : Row M :=
  fun j => fill (response B (assemble M (Pi.single j 1))) i.1 i.2

lemma coordinate (v : Row M) (j : AngleSlot M) : pairing v (Pi.single j 1) = v j := by
  simp [pairing,Pi.single_apply,mul_ite]

include q in
lemma components (i : AngleSlot (fine l M)) :
    S i.1 i.2 = P₁ i.1.1 i.2 + unrotated B i - P₁ (Torus.step i.1.1 i.1.2) i.2 := by
  funext j
  have w := q.identity i.1 i.2 (Pi.single j 1)
  simp only [coordinate] at w
  exact w

include q in
lemma unrotated_face (i : Face (fine l M)) : stencil S i = diff (unrotated B) i := by
  obtain ⟨⟨⟨x,a⟩,k⟩,b⟩ := i
  let y := Prediction.d (fine l M) a
  let z := Prediction.d (fine l M) b
  have w : x + y + z = x + z + y := by abel
  simp only [stencil,diff,YMCS.Ward.Path.curl,feet,AnalyticHistory.tail,AnalyticHistory.axis,
    AnalyticHistory.color]
  rw [components B P₁ S q ((x,a),k),components B P₁ S q ((x+y,b),k),
    components B P₁ S q ((x+z,a),k),components B P₁ S q ((x,b),k)]
  simp only [Torus.step]
  unfold y z Prediction.d at *
  rw [w]
  abel

lemma priced_row (l : ℕ+) (M : Shape) (x : Site (fine l M)) (v : Row M) (s : ℝ) :
    carries s l x AnalyticHistory.tail v = mass l s x v := by
  rw [carries,mass]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  simp only [Powers.penalty,scaledSite,rawMark,Slice.corner,Powers.unitAt,AnalyticHistory.tail]
  rw [YMCS.Ward.Path.scaled (by positivity),YMCS.Ward.Path.scaled (by positivity),one_div]
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
