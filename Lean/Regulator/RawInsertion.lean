import RawLine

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

def rows (η κ : ℝ) : Letter l M → Series (Letter l M) :=
  Sum.elim (fun i => line B κ i + (η*κ) • letter (.inl i) 1)
    (fun i => (2*κ) • feed l M i)

def point (η κ : ℝ) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  Sum.elim (fun i : Slot l M => highField B η κ u x i.1 i.2) (κ • u)

def Small (E₀ η κ : ℝ) := 0 ≤ κ ∧ 0 ≤ η ∧ 2*κ ≤ 1 ∧ 2*κ*E₀+η*κ ≤ 1

lemma rows_cost (f : Small E₀ η κ) (z : ∀ j, derivativeRow (response B) r j ≤ E₀) :
    Rows (marks l M) (marks l M) hr 1 (rows B η κ) := by
  obtain ⟨p,a,i,j⟩ := f
  rintro (v|v)
  · simp only [rows,marks,Sum.elim_inl]
    have g : cost (w (marks l M) hr {loc v}) (letter (Sum.inl v : Letter l M) 1) ≤ 1 := by
      rw [letter,atomCost]
      simp [w,Finsupp.support_single,marks]
    refine (addCost _ _ _).trans ((add_le_add (line_cost hr B p z v) ?_).trans j)
    rw [scaleCost,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) g
  simp only [rows,marks,Sum.elim_inr]
  rw [scaleCost,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (feed_cost hr _)).trans i

lemma rows_eval (hu : Box u) (hx : Box x) (η κ : ℝ) (i : Letter l M) :
    evaluate (unitPoint (argument u x) (box_arg u x hu hx)) (rows B η κ i) =
      (point B η κ u x i : ℂ) := by
  cases i with
  | inl i =>
    rw [rows,Sum.elim_inl,map_add,line_reading B u x hu hx,map_smul,letter_eval,mul_one]
    change ((κ • response B (assemble M u) i.1 i.2:ℝ):ℂ) + (η*κ) • (x i:ℂ) =
      (highField B η κ u x i.1 i.2:ℂ)
    rw [highField,atField,map_smul]
    change _ = (↑(κ * response B (assemble M u) i.1 i.2 + η*κ*x i):ℂ)
    rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,Complex.real_smul,smul_eq_mul,
      Complex.ofReal_mul]
  | inr i =>
    rw [rows,Sum.elim_inr,map_smul,feed,letter_eval,mul_one]
    change (2*κ) • (↑((1/2:ℝ)*u i):ℂ) = (↑(κ*u i):ℂ)
    rw [Complex.real_smul,← Complex.ofReal_mul]
    congr 1
    ring

theorem view_point (a : ℝ) :
    a • jointCL l M (point B η κ u x) = view B (a*κ) η u x := by
  change (a • assemble M (κ • u),a • highField B η κ u x) = _
  simp only [view,atField,highField,map_smul,smul_add,smul_smul,show a*(η*κ) = η*(a*κ) by ring]

include hr in
lemma rows_box (hu : Box u) (hx : Box x) (f : Small E₀ η κ)
    (z : ∀ j, derivativeRow (response B) r j ≤ E₀) : Box (point B η κ u x) := by
  intro i
  have j := (contract (unitPoint (argument u x) (box_arg u x hu hx)) _).trans
    (row_norm _ _ _ _ (rows_cost hr B f z) i)
  change ‖evaluate _ (rows B η κ i)‖ ≤ 1 at j
  rw [rows_eval B u x hu hx,Complex.norm_real,Real.norm_eq_abs] at j
  exact j

end TrialInput
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
