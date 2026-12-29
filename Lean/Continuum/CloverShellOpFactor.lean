import CloverShellOpStack
/-! A product estimate for the insertion matrices, using one empty heat factor for every blank site. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T A B : Mat I} {s j m d : ℕ}

variable {V : ℕ → Probe → Mat I}

structure Factors (V : ℕ → Probe → Mat I) (T : Mat I) : Prop where
  empty : ∀ m, V m .empty = T^(m+1)
  pair : ∀ {m d : ℕ} {f g : Probe}, block m 2 f → block d 2 g →
    V (m+1+d) (follow m f g) = V d g * V m f

lemma factor_norm [Nonempty I] (q : Factors V T) (x : Stack r) :
    ‖V x.steps x.probeAt‖ ≤ x.bill (fun f => ‖V r f‖) * ‖T‖^x.gaps := by
  induction x with
  | mark f h => simp [Stack.steps,Stack.probeAt,Stack.bill,Stack.gaps]
  | blank d =>
    simp only [Stack.steps,Stack.probeAt,Stack.bill,Stack.gaps,q.empty,one_mul]
    exact norm_pow_le _ _
  | glue x y a b =>
    rw [Stack.steps,Stack.probeAt,q.pair x.inside y.inside,Stack.bill,Stack.gaps,pow_add]
    exact (norm_mul_le _ _).trans ((mul_le_mul b a (norm_nonneg _)
      ((norm_nonneg _).trans b)).trans_eq (by ring))

lemma factor_power [Nonempty I] (q : Factors V T) (x : Stack r)
    (v : Probe → ℝ) (b : ∀ f, block r 2 f → ‖V r f‖^(2*i) ≤ v f)
    {z : ℝ} (a : ‖T‖^(2*i) ≤ z) :
    ‖V x.steps x.probeAt‖^(2*i) ≤ x.bill v * z^x.gaps := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (factor_norm q x) (2*i)).trans ?_
  rw [mul_pow,← pow_mul,mul_comm x.gaps,pow_mul ‖T‖]
  have u : x.bill (fun f => ‖V r f‖) ^ (2*i) ≤ x.bill v := by
    induction x with
    | mark f h => exact b f h
    | blank => simp [Stack.bill]
    | glue x y p q =>
      rw [Stack.bill,Stack.bill,mul_pow]
      exact mul_le_mul p q (pow_nonneg (y.nonneg (fun _ => norm_nonneg _)) _)
        ((pow_nonneg (x.nonneg (fun _ => norm_nonneg _)) _).trans p)
  exact mul_le_mul u (pow_le_pow_left₀ (by positivity) a _)
    (by positivity) ((pow_nonneg (x.nonneg (fun _ => norm_nonneg _)) _).trans u)

end Unpaired

end YMCS.Marked.Shell
end
