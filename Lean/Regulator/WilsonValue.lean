import WilsonBasis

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


lemma initial_raw (M : Shape) {T : Axis → Series Axis} (g : Recipe ρ b T)
    (p : 0 < ρ) (e : ρ ≤ 1/128) :
    ∃ G : Dens M, pays hr (3*facePrice r ρ) G ∧ ∀ v, Box v →
      SeriesGradient.total G v = (Torus.energy (lift (atField b v)):ℂ) := by
  have z (x : Site M) (i : Axis) := local_row (fineMark M) hr (by norm_num : (0:ℝ) ≤ 1)
    (plaquette_bound (singlePlace M) p.le e x (i+1) (i+2))
    (YMCS.MeanSeries.face_local locate WilsonFree.step_len (fineMark M) (singlePlace M)
      (by intros; rfl) ρ x (i+1) (i+2)) (input_rows hr g)
  let L := fun (x : Site M) (i : Axis) => place (fineMark M) (locate x) 1
    (plaquette (singlePlace M) ρ x (i+1) (i+2)) (rows T)
  refine ⟨fun x => ∑ i, L x i,?_,?_⟩
  · intro x
    refine (sumCost _ _ _).trans ((sum_le_sum (g := fun _ => facePrice r ρ)
      (fun i _ => (z x i).1)).trans ?_)
    simp [Axis]
  intro v hv
  obtain ⟨a,k,d⟩ := input_read g v hv
  rw [SeriesGradient.total,Torus.energy,Complex.ofReal_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [eval_eq _ _ hv,map_sum,Complex.ofReal_sum]
  refine sum_congr rfl (fun i _ => ?_)
  unfold L
  rw [(z x i).2.1 _ _ a k,faceAt,d]
  rfl

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
