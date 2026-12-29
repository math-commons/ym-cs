import RawJacobian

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

namespace Moving
variable (i j k : Slot l M)

lemma twice {T : Series (Letter l M)} (h : Starts 2 T) :
    HasDerivAt (fun t => evaluateReal T (argument 0 (bump 0 i t))) 0 0 := by
  have b : argument (0 : AngleSlot M → ℝ) (0 : Slot l M → ℝ) = 0 := by
    funext j; cases j <;> simp [argument]
  simp_rw [arg_bump,b,zero_add]
  let v := (Pi.single (.inl i) 1 : Letter l M → ℝ)
  have z : Box v := by
    intro j
    by_cases e : j = Sum.inl i <;> simp [v,e]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (ray_error (d := 1) v z h).congr' ?_
  filter_upwards with t
  rw [zero_add,zero_smul,zero_origin h,sub_zero,Complex.real_smul,Complex.ofReal_inv,
    pow_one,div_eq_inv_mul]

variable (model : TrialIdentity B P U ρ η) (linkage : LocalScore W P)
    (f : ∀ j, Starts 2 (P.force j)) (g : ∀ y, Starts 3 (U y))

include model linkage f g in
lemma identity_derivative :
    HasDerivAt (fun t => physicalGradient W B P ρ η 0 (bump 0 i t) i) 1 0 := by
  have p := (f i).plus (force_order (c := P.coefficient) W U (n := 2) g i)
  have q := (bump_coordinate 0 i i).sub (twice i p)
  rw [Matrix.one_apply_eq,sub_zero] at q
  refine q.congr_of_eventuallyEq ?_
  filter_upwards [(bump_pair 0 0 i).eventually (score_identity W B P U model linkage)] with t e
  exact e i

lemma origin :
    view B ρ η 0 0 = 0 := by
  have v : vector (0 : Slot l M → ℝ) = 0 := by ext; rfl
  simp [view,highField,atField,v]

lemma pulse_diag : pulse i.1 i.2 i.1 i.2 = 1 := by
  simp [pulse,unitAxis]

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
