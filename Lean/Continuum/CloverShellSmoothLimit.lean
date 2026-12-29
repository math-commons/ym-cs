import CloverShellSmoothRaw
/-! Finite-order changes commute with removal of the polynomial degree. Scale the signed expectation by the corresponding empty trace. -/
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

lemma variation_limit {a : ι → ℕ → ℂ} {f : ℕ → ℂ} (d h s : ℕ)
    (v : ∀ n, Tendsto (fun j => a j n) F (𝓝 (f n))) :
    Tendsto (fun j => variation d (a j) h s) F (𝓝 (variation d f h s)) := by
  induction h generalizing s with
  | zero => exact v s
  | succ h ih => exact (ih s).sub (ih (s+d))

def weightedRead (β : ℝ) (k : ℤ) (a b w : ℕ) (f : Probe) (s : ℕ) :=
  expectation β k (sample (dim s a b) f) * (Real.exp (penalty β k w s a b):ℂ)

lemma scaled_limit (p : 0 ≤ β) (l a b w : ℕ) (f : Probe) (s : ℕ) :
    Tendsto (fun j => scaledRaw β l j a b w f s) atTop (𝓝 (weightedRead β l a b w f s)) := by
  have t := penalty_limit p (l:ℤ) w s a b
  rw [Int.natAbs_natCast] at t
  refine ((value_limit p l (dim s a b) f).mul (Real.continuous_exp.continuousAt.tendsto.comp t).ofReal).congr
    fun j => ?_
  simp only [Function.comp_apply,valueAt,scaledRaw,resizeLog,Real.exp_sub,Real.exp_log (signed_pos p _ _ _)]
  rw [show (s:ℝ)/w * Real.log (Torus.Bridge.Chart.signedSum β l j (dim w a b)) = (s:ℝ) * (Real.log (Torus.Bridge.Chart.signedSum β l j (dim w a b))/w) by ring,
    Real.exp_nat_mul,Complex.ofReal_div,Complex.ofReal_pow,trace_quotient _ _ _ (signed_pos p _ _ _)]
  rfl

end Unpaired

end YMCS.Marked.Shell
end
