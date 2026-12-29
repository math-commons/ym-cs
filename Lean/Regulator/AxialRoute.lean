import AxialArea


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
variable (k : Axis) (w : TreeQuotient.Word Axis) (v : AngleSlot M)

lemma component_read :
    (focus B k v x i).re = fieldAt B k x i v := by
  rw [focus,Vacuum.components,vel,color_algebra,Complex.ofReal_re]
  rfl

lemma route_read :
    (TreeQuotient.path (d _) (focus B k v) x w).re = route (fieldAt B k) x w v := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [TreeQuotient.path,Complex.add_re,ih,route,Pi.add_apply]
    obtain ⟨j,c⟩ := a
    cases c <;> simp [letter,TreeQuotient.edge,hop,component_read]

lemma segment_part (A : Links (fine l M) (Row M)) :
    route A x (TreeQuotient.segment i n) = part x i n A := by
  induction n generalizing x with
  | zero => simp [TreeQuotient.segment,route,part]
  | succ n ih =>
    rw [TreeQuotient.segment,List.replicate_succ,route]
    simp only [letter,hop,TreeQuotient.signed,Bool.false_eq_true,if_false]
    rw [← TreeQuotient.segment,ih,part,part,sum_range_succ']
    simp only [go,zero_smul,add_zero,add_smul,one_smul,← add_assoc]
    rw [add_comm]
    apply congrArg (· + A x i)
    exact sum_congr rfl fun a _ => by rw [add_right_comm]

def meanError (y : Site M) (i k : Axis) : Row M :=
  (Fintype.card (Seeds l):ℝ)⁻¹ • ∑ t : Seeds l, detour (start l y) i (fieldAt B k) (walks l t)

lemma mean_jet (y : Site M) :
    predictionAt B y i k = part (start l y) i l.val (fieldAt B k) + meanError B y i k := by
  funext v
  rw [predictionAt,TreeQuotient.Grid.detour,Pi.sub_apply,Pi.sub_apply,TreeQuotient.grad,
    TreeQuotient.Grid.straight,TreeQuotient.Grid.leg,TreeQuotient.Grid.leg]
  have f (z : ℂ) : ((Fintype.card (Seeds l) : ℂ)⁻¹*z).re =
      (Fintype.card (Seeds l) : ℝ)⁻¹*z.re := by
    rw [← Complex.re_ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  simp only [grid,aligned,Complex.sub_re,Complex.re_sum,f,route_read,segment_part,meanError,
    Pi.add_apply,Pi.smul_apply,Finset.sum_apply,detour,Pi.sub_apply,smul_eq_mul,
    sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,go,← mul_sum,Pi.mul_apply,Pi.natCast_apply]
  have h : (Fintype.card (Seeds l):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
