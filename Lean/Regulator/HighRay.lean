import MixedClassical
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

variable {m Λ D₁ q J₀ : ℝ}


namespace HighRay
open TwoFields (strip strip_coeff)
variable (G₀ : Series (Letter l M)) (hu : Box u) (hx : Box x)

def along (t : ℝ) := evaluateReal G₀ (Sum.elim (t • x) u)
def power (n : Letter l M →₀ ℕ) :=
  Occurrence.power (fun i => ((Sum.elim x u i:ℝ):ℂ)) n
abbrev order (n : Letter l M →₀ ℕ) := deg (TwoFields.high n)

lemma scaled (t : ℝ) (n : Letter l M →₀ ℕ) :
    power u (t • x) n = (t:ℂ)^order n * power u x n := by
  have c (x : Slot l M → ℝ) :
      (fun i => ((Sum.elim x u i:ℝ):ℂ)) = TwoFields.combined x (fun i => (u i:ℂ)) := by
    funext i; cases i <;> rfl
  rw [power,power,c,c,TwoFields.combined,TwoFields.combined,TwoFields.both_power,
    TwoFields.both_power,value_scaled,mul_assoc]

lemma sum (t : ℝ) :
    along u x G₀ t = ∑' n, (t:ℂ)^order n * (power u x n * AbsoluteSeries.entry n G₀) := by
  refine tsum_congr fun n => ?_
  rw [← mul_assoc,← scaled]
  simp only [SeriesGradient.term,slots,prod_sigma,prod_const,card_range,power,
    Occurrence.power,Finsupp.prod]
  exact mul_comm _ _

def layer (d : ℕ) := strip d G₀ - strip (d+1) G₀

lemma layer_scale (d : ℕ) (t : ℝ) :
    along u x (layer G₀ d) t = (t:ℂ)^(d+1) * along u x (layer G₀ d) 1 := by
  rw [sum,sum,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Complex.ofReal_one,one_pow,one_mul]
  by_cases a : order n = d+1
  · rw [a]
  have b : (d < order n) ↔ d+1 < order n := by omega
  rw [layer,sub_eq_add_neg,← neg_one_smul ℝ,AbsoluteSeries.add,AbsoluteSeries.scale,
    strip_coeff,strip_coeff]
  simp only [order] at b
  by_cases c : d+1 < deg (TwoFields.high n) <;> simp [b,c]

include hu hx in
lemma tail (d : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    ‖along u x (strip d G₀) t‖ ≤ |t|^(d+1) * ‖G₀‖ := by
  rw [sum]
  have b := (absolute G₀).1.hasSum.mul_left (|t|^(d+1))
  refine (tsum_of_norm_bounded b ?_).trans (mul_le_mul_of_nonneg_left (absolute G₀).2 (by positivity))
  intro n
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,strip_coeff]
  split
  next hd =>
    exact mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) ht hd)
      (Evaluation.bounded (unitPoint _ (both u x hu hx)) n G₀) (norm_nonneg _) (by positivity)
  next => simp; positivity

end HighRay
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
