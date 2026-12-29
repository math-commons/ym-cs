import GaugePulse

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

variable (v : Row M) (i : Edge l M) (k : Axis)

def original (i : Edge l M) (k : Axis) :=
  S i k - (P₁ i.1 k - P₁ (step i.1 i.2) k)

def inputs (η : ℝ) : InputsAt l M :=
  fun i j => if j.1 = 0 then code l (P₁ i.1 j.2) else
    if j.1 = 1 then withHigh η i j.2 (original P₁ S i j.2) else
    code l (P₁ (step i.1 i.2) j.2)

theorem begins (η : ℝ) (j : Index) :
    Starts 1 (inputs P₁ S η i j) := by
  rw [inputs]
  split_ifs
  · exact exact_degree (support_one (code_entry _ _))
  · exact exact_degree (withHigh_pure _ _ _ _)
  exact exact_degree (support_one (code_entry _ _))

lemma difference (v w : Row M) : pairing (v-w) u = pairing v u - pairing w u := by
  simp only [pairing,Pi.sub_apply,sub_mul,sum_sub_distrib]

include q in
theorem original_read (y : Variables l M) :
    pairing (original P₁ S i k) y.1 = fill (response B (assemble M y.1)) i k := by
  rw [original,difference,difference,q.identity]
  ring

include q in
theorem inputs_read (y : Variables l M) (a : Box (argumentAt y)) (j : Index) :
    evaluateReal (inputs P₁ S η i j) (argumentAt y) =
      (packet B η (gauge P₁) y i j:ℂ) := by
  rw [inputs,packet]
  split_ifs
  · exact code_read _ _ a
  · rw [withHigh_read _ _ _ _ _ a,original_read B P₁ S q i j.2,raw_value]
  exact code_read _ _ a

include q in
theorem slope_read (y : Variables l M) (a : Box (argumentAt y)) :
    evaluateReal (smoothed S η (i,k)) (argumentAt y) =
      (slope (packet B η (gauge P₁) y i) k:ℂ) := by
  change evaluateReal (withHigh η i k (S i k)) _ = _
  rw [withHigh_read _ _ _ _ _ a,q.identity]
  simp [slope,part,packet,gauge,raw_value]
  ring

end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
