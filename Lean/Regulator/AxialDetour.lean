import EnvelopeBound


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
namespace Axial

variable (x : Site (fine l M)) (i j : Axis) (n : ℕ)
variable (A S : Links (fine l M) (Row M)) (p : Site (fine l M) → Row M)
variable {b₁ : ℝ} {U : Finset Axis}
variable (w : TreeQuotient.Word Axis) (a : Axis × Bool)

def hop (a : Axis × Bool) := TreeQuotient.signed (d (fine l M)) a
def base (a : Axis × Bool) := if a.2 then x-d _ a.1 else x
def letter (a : Axis × Bool) := if a.2 then -A (x-d _ a.1) a.1 else A x a.1
def route (A : Links (fine l M) (Row M)) (x : Site (fine l M)) :
    TreeQuotient.Word Axis → Row M
  | [] => 0
  | a :: w => letter x A a + route A (x+hop (l := l) (M := M) a) w

def detour := part (x + TreeQuotient.offset (d _) w) i l.val A +
  route A x w - route A (go x i l.val) w - part x i l.val A

lemma move : go (x+hop (l := l) (M := M) a) i n = go x i n + hop (l := l) (M := M) a := by
  rw [go,go,add_right_comm]

lemma edge_defect :
    part (x+hop (l := l) (M := M) a) i l.val A + letter x A a -
      letter (go x i l.val) A a - part x i l.val A =
     if a.2 then slab (base x a) i a.1 l.val A else -slab (base x a) i a.1 l.val A := by
  obtain ⟨j,c⟩ := a
  cases c
  · simp only [hop,TreeQuotient.signed,letter,base,Bool.false_eq_true,if_false,sweep]
    abel
  simp only [hop,TreeQuotient.signed,letter,base,if_true,sweep,← sub_eq_add_neg,sub_add_cancel]
  rw [show go (x-d _ j) i l.val = go x i l.val - d _ j by rw [go,go]; abel]
  abel

lemma split_path :
    detour x i A (a::w) =
      detour (x+hop (l := l) (M := M) a) i A w +
        (if a.2 then slab (base x a) i a.1 l.val A else -slab (base x a) i a.1 l.val A) := by
  rw [← edge_defect]
  simp only [detour,route,move]
  simp only [TreeQuotient.offset,List.map_cons,List.sum_cons,hop,add_assoc]
  abel

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
