import MatrixDisk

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

lemma scaled_letter {I : Type} (i : I) (d : ℝ) :
    letter i d = d • variableRow i := by
  rw [letter,variableRow,atom,atom,← UniformSpace.Completion.coe_smul,
    AddMonoidAlgebra.smul_single,Complex.real_smul,mul_one]

lemma straight_low (l : ℕ+) (M : Shape) (i : AngleSlot M) :
    straight l M (.inr i) = (1/16:ℝ) • variableRow i := by
  rw [straight,Pi.smul_apply,Sum.elim_inr,Pi.smul_apply,half,extRows,scaled_letter,
    smul_smul,smul_smul]
  norm_num

lemma straight_high (i : Slot l M) : straight l M (.inl i) = 0 := by
  rw [straight,Pi.smul_apply,Sum.elim_inl,Pi.zero_apply,smul_zero]

lemma straight_norm (l : ℕ+) (M : Shape) (i : Letter l M) : ‖straight l M i‖ ≤ 1 := by
  cases i with
  | inl j => rw [straight_high,norm_zero]; norm_num
  | inr j =>
    rw [straight_low,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
    exact (mul_le_of_le_one_right (by norm_num) (oneRow _)).trans (by norm_num)

lemma code_value (l : ℕ+) (v : Row M) :
    subst (code l v) (straight l M) = ∑ i, (v i/2) • variableRow i := by
  change applyRows _ (straight_norm _ _) _ = _
  rw [code,map_sum]
  refine sum_congr rfl fun i _ => ?_
  change subst (letter (.inr i) (↑(8*v i):ℂ)) (straight l M) = _
  rw [scaled_letter,subst_smul _ _ _ (straight_norm _ _),readsRow,straight_low,smul_smul]
  congr 1
  ring

lemma drop_free (i : Edge l M) (k : Axis) :
    subst (freeIn i k) (straight l M) = 0 := by
  rw [freeIn]
  split
  · exact map_zero (applyRows _ (straight_norm _ _))
  · change subst (variableRow _) (straight l M) = _
    rw [readsRow,straight_high]

lemma matrix_reference (η : ℝ) (i : AngleSlot (fine l M)) :
    reference (smoothed S η) i = ∑ j, (S i.1 i.2 j) • variableRow j := by
  have e (x y : Series (Letter l M)) :
      subst (x+y) (straight l M) = subst x (straight l M) + subst y (straight l M) :=
    map_add (applyRows _ (straight_norm _ _)) x y
  rw [Conversion.reference,Conversion.base,smoothed,withHigh,e,code_value,subst_smul _ _ _ (straight_norm _ _),
    drop_free,smul_zero,add_zero,smul_sum]
  exact sum_congr rfl fun i _ => by rw [smul_smul]; congr 1; ring
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
