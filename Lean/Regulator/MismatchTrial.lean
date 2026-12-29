import RawInsertion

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

variable (ht : 0 < τ)

variable {κ E₀ : ℝ}
namespace TrialInput

variable (Q : Mismatches l M) {a : ℝ}
    (f : Small E₀ η κ) (z : ∀ j, derivativeRow (response B) r j ≤ E₀)

def terms (η κ : ℝ) (j : Site M × Axis) := subst (Q j) (rows B η κ)

def value (η κ b : ℝ) : Joint l M :=
  fun x => ((b^2)⁻¹/τ) • ∑ i : Axis, terms B Q η κ (x,i)

def expense (τ b K : ℝ) := |(b^2)⁻¹/τ| * (3*K)

include f z
lemma cost_term (y : Site M × Axis)
    (q : cost (w (marks l M) hr {Slice.corner l M y.1}) (Q y) ≤ K) :
    cost (w (marks l M) hr {Slice.corner l M y.1}) (terms B Q η κ y) ≤ K := by
  have k := move (marks l M) hr (marks l M) hr {Slice.corner l M y.1} id (Q y)
    (rows B η κ) (fun _ _ => le_rfl) (rows_cost hr B f z)
  rw [Set.image_id] at k
  exact k.trans q

lemma cost_value
    (q : ∀ y, cost (w (marks l M) hr {Slice.corner l M y.1}) (Q y) ≤ K) :
    jointPays hr (expense τ b K) (value B Q η κ b) := by
  intro y
  rw [value,scaleCost,expense]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (sumCost _ _ _).trans ((sum_le_sum (fun i _ => cost_term hr B Q f z (y,i) (q _))).trans ?_)
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,le_refl]

def ModelsLag (l : ℕ+) (M : Shape) (Q : Mismatches l M) (a : ℝ) :=
  ∀ (v : Letter l M → ℝ) hv i, evaluate (unitPoint v hv) (Q i) =
    ↑(defect (lag l M (rawPoint (a • (jointCL l M v).2))
      (lift (a • (jointCL l M v).1)) i))

include hr in
lemma term_read (hu : Box u) (hx : Box x) (q : ModelsLag l M Q a) (i) :
    evaluate (unitPoint (argument u x) (box_arg u x hu hx)) (terms B Q η κ i) =
      ↑(defect (lag l M (rawPoint (highField B η (a*κ) u x))
        (lift (atField (a*κ) u)) i)) := by
  have p := rows_box hr B u x hu hx f z
  have w := view_point B u x (η := η) (κ := κ) a
  have y : a • (jointCL l M (point B η κ u x)).1 = atField (a*κ) u :=
    congrArg Prod.fst w
  have t : a • (jointCL l M (point B η κ u x)).2 = highField B η (a*κ) u x :=
    congrArg Prod.snd w
  rw [terms,← eval_eq,apply_rows (row_norm _ _ _ _ (rows_cost hr B f z)) _ p
    (rows_eval B u x hu hx η κ),eval_eq _ _ p,q,y,t]

include hr in
theorem read_value (hu : Box u) (hx : Box x) (q : ModelsLag l M Q a) :
    SeriesGradient.total (value B Q η κ (a*κ)) (argument u x) =
      (penalty B (a*κ) η u x : ℂ) := by
  simp only [SeriesGradient.total,value,eval_eq _ _ (box_arg u x hu hx),map_smul,map_sum,
    term_read hr B u x Q f z hu hx q,← smul_sum,penalty,distance]
  rw [sum_comm]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sum]
  ring

end TrialInput
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
