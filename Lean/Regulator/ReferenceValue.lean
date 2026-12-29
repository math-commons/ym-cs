import ReferenceData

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

variable {D₀ : ℝ} (P : Background l M)

variable (L : Lift l M) (s : 0 < ρ) (e : ρ ≤ 1)

variable (cap : Reference P L D h R D₀ δ)


include cap
lemma value_price {Z : Displacement l M} (c : Rows loc (rawMark l M) h.le (1/2) Z)
    (x : Site M) :
    cost (w (rawMark l M) h.le {Slice.corner l M x}) (baseValue P Z x) ≤ 3*R := by
  have u := cap.low x
  rw [same_cost h.le l] at u
  have f := (select_bound _ (2 ≤ ·) _).trans (cap.quad x)
  have j := move_cost loc (rawMark l M) h.le (Slice.corner l M x)
    (fromDegree 2 (P.quad x)) c
  have g := move_cost _ _ _ (Slice.corner l M x) (P.rest x) (joins (half_bound h.le l M) c)
  exact (addCost _ _ _).trans ((add_le_add ((addCost _ _ _).trans (add_le_add u (j.trans f)))
    (g.trans (cap.rest x))).trans (by linarith))

include s e
theorem reference_bound (X : Displacement l M) (u : Rows loc (rawMark l M) h.le (1/2) X)
    (f : ClassicalTail.Stationary (adjusted P L ρ).force (half M) X) :
    pays h.le (3*R*ρ^3) (fun x => fromDegree 5 (baseValue (adjusted P L ρ) X x)) := by
  have t := half_bound h.le l M
  obtain ⟨Z,c,z⟩ := ClassicalTail.find _ _ _ cap.force le_rfl t
  have v : Rows loc (rawMark l M) h.le (1/2) Z :=
    fun i => (c i).trans (by norm_num)
  have eq := reference _ _ _ s e t (half_dilate s e) v z cap.force u f
  intro x
  have j := energy_reference _ _ _ s e (P.low x) (P.quad x) (P.rest x)
    u v t (half_dilate s e) eq
  change baseValue (adjusted P L ρ) X x = energyAt ρ (baseValue P Z x) at j
  dsimp only
  rw [same_cost h.le l,j,energy_cut s e]
  refine (price_at s e _ _ 3).trans ((mul_le_mul_of_nonneg_left
    (value_price h P L cap v x) (by positivity)).trans_eq ?_)
  ring

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
