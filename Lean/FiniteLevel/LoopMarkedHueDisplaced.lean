import LoopMarkedHueLinkAct
/-!
# Exact simultaneous covariance of the stationary center and the whitening displacement
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Hue
open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Combined Combined.Axial
open Schur.Estimate LatticePaths Prediction Germ Stationary
open ScoreRows ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible YMCS.Marked.XJ.Match.Compatible.LocalLift
variable {l : ℕ+} {M : Shape} {β τ r c : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    {P : Potential l M} {S : EdgeRows l M} (rep : Representative B P S r c)
    {k : ℤ} {p : Setup l τ k} {H : ℝ}
open Matrix Comparison Stable YMCS.MeanSeries
variable {t b ε δ ξ : ℝ} {m H₀ R K : ℝ} {s₀ s : Scale l m H₀}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {E : Branch l M β τ A}
    {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable (g : SU) {u : Row M} (hu : ‖u‖ ≤ b) (hg : ‖spinRow g u‖ ≤ b)
   (W : CoreForm E t u) (V : CoreForm E t (spinRow g u))

include mv hu hg

theorem spin_center :
    E.center (expPoint t (spinRow g u)) =
      rotate (fun _ => g) (E.center (expPoint t u)) ∧
    Previous (l:=l) (M:=M) (normalizedAction β A) (E.center (expPoint t u)) (fun _ => g) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,core,_,cover,margin,_⟩ := mv.data
  have h := cover.2.2 (hu.trans_lt margin)
  have d := cover.2.2 (hg.trans_lt margin)
  rw [exp_spin] at d ⊢
  exact ⟨core.kinetic.matched.1 _ _ h d,core.kinetic.matched.2.2.2 _ _ h d⟩

theorem spin_offset (X : Modes l M) :
    Slice.offset V ε (act g X) =
      change l M (fun _ => g) (Slice.offset W ε X) := by
  obtain ⟨h,d⟩ := spin_center mv g hu hg
  have k : ∀ W' : Form (Slice.bare l M τ (normalizedAction β A)
      (rotate (fun _ => g) (expPoint t u)) (rotate (fun _ => g) (E.center (expPoint t u)))),
      Slice.offset W' ε (act g X) =
        change l M (fun _ => g) (Slice.offset W ε X) :=
    fun W' => offset_pair W W' d ε X
  rw [← h,← exp_spin] at k
  exact k V

theorem spin_displaced (X : Modes l M) :
    displaced V ε (act g X) = rotate (fun _ => g) (displaced W ε X) := by
  rw [displaced,spin_offset mv g hu hg W V,displaced,(spin_center mv g hu hg).1]
  exact Slice.raw (l:=l) (M:=M) (U:=E.center (expPoint t u))
    (fun _ => g) (Slice.offset W ε X).ofLp

#print axioms spin_center
#print axioms spin_offset
#print axioms spin_displaced
end YMCS.Torus.WilsonLoop.Marked.Ball.Hue
