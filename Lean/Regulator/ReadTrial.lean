import TrialFields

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



lemma apply_rows {I J : Type} {T : I → Series J} {u : J → ℝ} {v : I → ℝ}
    (a : ∀ j, ‖T j‖ ≤ 1) (hu : Box u) (hv : Box v)
    (f : ∀ i, evaluate (unitPoint u hu) (T i) = (v i:ℂ)) (F : Series I) :
    evaluateReal (subst F T) u = evaluateReal F v := by
  rw [eval_eq _ _ hu,eval_eq _ _ hv]
  refine AbsoluteComposition.eval (fun _ => ()) (le_refl (0:ℝ)) Set.univ (fun _ => ()) F T
    (fun _ => Set.mem_univ _) (fun i => by rw [flat]; exact a i) _ _ ?_
  intro i
  rw [unitPoint,unitPoint,Occurrence.point]
  exact f i

def result := fun j => output (P.low j) (P.quad j) (P.rest j) (reduced U j) Y (half M)

lemma half_reads (hu : Box u) (i : AngleSlot M) :
    evaluate (unitPoint u hu) (half M i) = (((1/2:ℝ) • u) i:ℂ) := by
  rw [half,extRows,letter_eval,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_comm]

lemma sum_read {I : Type} {v : I → ℝ} (hv : Box v) (F G : Series I) :
    evaluateReal (F+G) v = evaluateReal F v + evaluateReal G v := by
  rw [eval_eq _ _ hv,eval_eq F _ hv,eval_eq G _ hv,map_add]

theorem read_result (hu : Box u) (hx : Box x)
    (a : ∀ i, ‖Y i‖ ≤ 1) (f : ∀ i, evaluate (unitPoint u hu) (Y i) = (x i:ℂ)) :
    SeriesGradient.total (result P U Y) u = combinedAt P U u x := by
  have z : ∀ i, ‖Sum.elim Y (half M) i‖ ≤ 1 := by
    rintro (i|i)
    · exact a i
    exact (row_norm _ _ _ _ (half_bound (le_refl (0:ℝ)) l M) i).trans (by norm_num)
  have y : ∀ i, evaluate (unitPoint u hu) (Sum.elim Y (half M) i) =
      (argument u x i:ℂ) := by
    rintro (i|i)
    · exact f i
    exact half_reads u hu i
  have g := apply_rows z hu (box_arg u x hu hx) y
  simp only [SeriesGradient.total,result,output,ClassicalTail.polynomial,sum_read hu,apply_rows a hu hx f,
    g,sum_add_distrib]
  unfold combinedAt lowAt SeriesGradient.total
  congr 1
  simp_rw [eval_eq _ _ (box_arg u x hu hx)]
  exact reduced_read U _ (box_arg u x hu hx)

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
