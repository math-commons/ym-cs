import CloverShellLayoutDifference
/-! Relate the normalized excess free energy to a scaled partition function. -/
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
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {w l h : ℕ} {ρ X Y : ℝ}
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {T A : Mat I}
open Torus.Bridge

def normalizer (w : ℕ) (X : ℝ) := Real.exp (Real.log X / w)

lemma normalizer_pos (w : ℕ) (X : ℝ) : 0 < normalizer w X := Real.exp_pos _

lemma normalizer_pow (h : 0 < w) (p : 0 < X) : (normalizer w X)^w = X := by
  rw [normalizer,← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity),Real.exp_log p]

lemma normalizer_ratio (w s : ℕ) (X : ℝ) (q : 0 < Y) :
    ‖(Y:ℂ) / (normalizer w X:ℂ)^s‖ =
      Real.exp (Real.log Y - (s:ℝ)/w * Real.log X) := by
  rw [norm_div,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg q.le,
    Real.norm_of_nonneg (normalizer_pos _ _).le,Real.exp_sub,Real.exp_log q,normalizer,
    ← Real.exp_nat_mul]
  congr 2
  ring

lemma trace_quotient (x : ℂ) (ρ : ℝ) (s : ℕ) (q : 0 < Y) :
    x / (Y:ℂ) * ((Y:ℂ) / (ρ:ℂ)^s) = x / (ρ:ℂ)^s := by
  rw [← mul_div_assoc,div_mul_cancel₀ _ (by exact_mod_cast q.ne')]

end Unpaired

end YMCS.Marked.Shell
end
