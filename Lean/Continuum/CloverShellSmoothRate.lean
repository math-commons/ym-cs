import CloverShellSmoothDyadic
import CloverShellOpJoint
/-! Bounds on normalized transfer operators that persist as the signed polynomial order grows. -/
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

def rad (β : ℝ) (l j a b i : ℕ) :=
  normalizer (2*i) (Chart.signedSum β l j (dim (2*i) a b))

def Charged (β : ℝ) (l a b i : ℕ) (B : ℝ) (r : ℕ) (f : Probe) (m : ℕ) (t : ℝ) :=
  ∀ᶠ j in atTop, ∀ (H : Heat) (V : ℕ → Probe → Mat H.J), JointRead β l j a b H V →
    ‖V r f‖ ≤ Real.exp ((m:ℝ)*B - t/32) * rad β l j a b i ^ (r+1)

lemma charged_empty (p : 0 ≤ β) (l a b : ℕ) (t : 0 < i)
    {H : Heat} {V : ℕ → Probe → Mat H.J} (q : JointRead β l j a b H V) (r : ℕ) :
    ‖V r .empty‖ ≤ rad β l j a b i ^ (r+1) := by
  haveI : Nonempty H.J := heat_nonempty H (by
    have g := q.2.1 1 one_pos
    rw [pow_one] at g
    rw [g,Complex.ofReal_re]
    exact signed_pos p _ _ _)
  have u := trace_power (frame H.positive) (2*i)
  rw [q.2.1 _ (by omega),Complex.ofReal_re] at u
  rw [q.1.empty]
  refine (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  apply le_of_pow_le_pow_left₀ (by omega : 2*i ≠ 0) (normalizer_pos _ _).le
  rw [normalizer_pow (by omega) (signed_pos p _ _ _)]
  exact u
end Unpaired

end YMCS.Marked.Shell
end
