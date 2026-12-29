import FrameTaylor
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


namespace Frame
open YMCS.Torus.WilsonFree (Six chooseSide)

open Conversion
abbrev Motion (l : ℕ+) (M : Shape) := Slot l M → Series (Letter l M)
variable (A₀ : Chart) (X Z : Motion l M) {s₀ d ε : ℝ} (hs : 0 ≤ s₀)
  (f : Rows (markAt l M) (mix l M) hs d X)
  (g : Rows (markAt l M) (mix l M) hs ε Z)
  (sm : d ≤ A₀.radius/2) (ti : ε ≤ A₀.radius/2) (po : 0 ≤ ε)
  (a : Free l M)

def inputs (a : Free l M) : Six → Series (Letter l M) :=
  A₀.radius⁻¹ • chooseSide (fun j => X (a,j)) (fun j => Z (a,j))

def step (i : Slot l M) :=
  subst (A₀.row i.2) (inputs A₀ X Z i.1) - subst (A₀.row i.2) (inputs A₀ X 0 i.1)

include f g sm ti in
lemma small :
    Rows (fun _ => locate a.val.1) (mix l M) hs (1/2) (inputs A₀ X Z a) := by
  intro j
  have p := A₀.pos
  rw [inputs,Pi.smul_apply,scaleCost,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p]
  rw [chooseSide,mul_one_div]
  split
  · exact (g (a,j.2)).trans ti
  exact (f (a,j.2)).trans sm

include f sm in
lemma first :
    Rows (fun _ => locate a.val.1) (mix l M) hs (1/2) (inputs A₀ X 0 a) :=
  small A₀ X 0 hs f (ε := 0) (fun _ => by simp [zeroCost]) sm (half_pos A₀.pos).le a

include f g sm ti po in
theorem price :
    Rows (markAt l M) (mix l M) hs (A₀.radius⁻¹ * ε) (step A₀ X Z) := by
  intro i
  have p := A₀.pos
  have h (j : Six) : cost (w (mix l M) hs {locate i.1.val.1})
      (inputs A₀ X Z i.1 j - inputs A₀ X 0 i.1 j) ≤ A₀.radius⁻¹ * ε := by
    rw [inputs,inputs,Pi.smul_apply,Pi.smul_apply,chooseSide,chooseSide]
    split
    · rw [Pi.zero_apply,smul_zero,sub_zero,scaleCost,abs_of_pos (inv_pos.mpr p)]
      exact mul_le_mul_of_nonneg_left (g (i.1,j.2)) (by positivity)
    rw [sub_self,zeroCost]
    positivity
  have b := first A₀ X hs f sm i.1
  have c := AbsoluteComposition.variation (mix l M) hs {locate i.1.val.1} (fun _ => locate i.1.val.1)
    (A₀.row i.2) _ _ (by simp) (by norm_num : (1/2:ℝ)<1)
    (by positivity : 0 ≤ A₀.radius⁻¹ * ε) (small A₀ X Z hs f g sm ti i.1)
    (fun j => (b j).trans (by norm_num)) h
  simp only [Metric.diam_singleton,mul_zero,Real.exp_zero,one_mul] at c
  exact c.trans ((mul_le_mul_of_nonneg_right (A₀.small i.2)
    (div_nonneg (by positivity) (by norm_num))).trans_eq (by ring))

include f g sm ti in
theorem vanishes (v : InputValue M)
    (zero : ∀ j, evaluate (Conversion.atZero v l) (Z j) = 0) :
    evaluate (Conversion.atZero v l) (step A₀ X Z i) = 0 := by
  rw [step,map_sub,sub_eq_zero]
  apply same_values
    (fun j => (row_norm _ _ _ _ (small A₀ X Z hs f g sm ti i.1) j).trans (by norm_num))
    (fun j => (row_norm _ _ _ _ (first A₀ X hs f sm i.1) j).trans (by norm_num))
  intro j
  simp only [inputs,Pi.smul_apply,chooseSide]
  split
  · rw [map_smul,zero,Pi.zero_apply,smul_zero,smul_zero,map_zero]
  rfl

end Frame
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
