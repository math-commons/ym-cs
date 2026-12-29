import MixedHaar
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


open Conversion
variable (A₀ : Frame.Chart) {κ z s₀ d₀ : ℝ} (ht : 0 < t) (lt : t ≤ ρ)
  (a : 0 < η) (o : Window l r D D₀ R η)
  (j₀ : 0 ≤ J₀) (er : J₀*t ≤ 1)

variable (T : Fields M) (U₀ : Fields (fine l M))
  (it : ConversionAt Angular.test (t/2) T) (ou : ConversionAt Angular.undo t U₀)
  (ds : Disk t J₀)
  (X : Displacement l M) (V : SeriesMat l M)
  (noise : Budget A₀ l r D R E J₀ Λ q t η z)
  (rawBound : Rows loc (rawMark l M) hr (sizeAt l r D R E t) Y)
  (matrix : KernelRows.Rows (geo l M hr) V (rootRate l r Λ q))
  (hs : 0 ≤ s₀) (dr : s₀ ≤ r*(1/l.val))

variable {A₀ T X V h B}
  (g : Prepared A₀ h D R E J₀ Λ q t η z T (rawSeries B t η X) V)
  (hu : Box u) (hx : Box x)
  (hw : Box (enter t u))
  (point : ∀ j, evaluate (unitPoint (enter t u) hw) (rawSeries B t η X j) =
               (selected B (atField t (enter t u)) j.1 j.2:ℂ))
  (O : Op l M)
  (ev : Jacobian.read (unitPoint (enter t u) hw) V = mat O)

variable (small : z*rootRate l r Λ q ≤ 1/4) (j₀ : Free l M)

def mixedValue {I : Type} [Fintype I] (G : I → Series (Letter l M))
    (x : Slot l M → ℝ) (u : AngleSlot M → ℝ) :=
  ∑ i, evaluateReal (G i) (Sum.elim x u)

include hu hx in
lemma strip_zero {I : Type} [Fintype I] (G : I → Series (Letter l M)) :
    mixedValue (fun i => TwoFields.strip 0 (G i)) x u =
      mixedValue G x u - mixedValue G 0 u := by
  simp only [mixedValue,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simpa only [HighRay.along,zero_smul,one_smul] using
    (HighRay.constant u x (G i) hu hx (t := 1) (by simp)).symm

lemma injection_zero (z : ℝ) :
    injection O z 0 = 0 := by
  rw [injection,show (vector 0 : Space2 l M) = 0 from rfl,map_zero,smul_zero]

include g ev small hu hx
lemma Prepared.haar_uncentered :
    Complex.exp (mixedValue (fun j => Radial.jac (squared T V z j)) x u) =
      (haarSin (injection O z x):ℂ) := by
  rw [mixedValue,Complex.exp_sum,haarSin,Complex.ofReal_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [eval_eq _ _ (both u x hu hx)]
  exact (g.radial (le_refl 0) (by positivity) small j).2 _ _
    (g.square_eval u x hu hx hw O ev j)

theorem Prepared.haar_value :
    Complex.exp (mixedValue (haar T V z) x u) =
      (haarSin (injection O z x):ℂ) := by
  have y := g.haar_uncentered u 0 hu (fun _ => by simp) hw O ev small
  rw [injection_zero] at y
  have w : haarSin (0 : Space2 l M) = 1 := by simp [haarSin]
  rw [w,Complex.ofReal_one] at y
  unfold haar
  rw [strip_zero u x hu hx,Complex.exp_sub,y,div_one]
  exact g.haar_uncentered u x hu hx hw O ev small
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
