import CloverShellCascadeVanish
/-! Expansion of the actual signed kernel about its own conditional means. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

open scoped Matrix.Norms.L2Operator
variable {ρ d : ℝ} {hρ : 0 ≤ ρ} {a : Layer t}
    {B₀ E₀ : Branch l M β τ A} {J : Schur.Cov (fine l M)}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open YMCS.Marked.Shell.MarkFlow
variable {α : ℝ}

variable {I : Type*} {D₁ c : ℝ}


open Forest (Tall flat pay_log)
variable {δ : ℝ} {n : ℕ}

open YMCS.Ward.Path
variable {K : ℝ} {v : Site (fine l M) → ℝ} {y : Site (fine l M)} {b : ℝ}

variable (S : Finset I) (x : I → Site (fine l M)) (a : I → Torus.Label) (z : I → ℂ)

def shiftedWord (β : ℝ) (U : Field (fine l M)) :=
  ∏ i ∈ S, (Torus.Y β U (x i) (a i) - z i)

def shifts (D : Window l M) (τ B : ℝ) (k : ℤ) (V : Field M) (i : I) :=
  muAt D τ B k V (x i) (a i) - z i

lemma shifted_cont (β : ℝ) : Continuous (shiftedWord S x a z β) :=
  continuous_finsetProd _ fun _ _ => (Y_continuous _ _ _).sub continuous_const

theorem window_expand (p : 0 ≤ B/τ) (k : ℤ) (D : Window l M) (V : Field M) :
    windowMean D τ B k V (shiftedWord S x a z (l.val*B)) =
      ∑ T ∈ S.powerset, momentAt D τ B k V T x a *
        ∏ i ∈ S \ T, shifts x a z D τ B k V i := by
  let m := fun i => muAt D τ B k V (x i) (a i)
  let w (T : Finset I) (U : Field (fine l M)) :=
    D.cut.K (B/τ) U V • (density (l.val*B) k U * shiftedWord T x a m (l.val*B) U)
  let d (T : Finset I) := ∏ i ∈ S \ T, shifts x a z D τ B k V i
  have h (T : Finset I) (_ : T ∈ S.powerset) :
      Integrable (fun U => w T U * d T) (prior (fine l M)) :=
    (D.cut.fiber p (inserted_int _ k (shifted_cont T x a m _)) V).mul_const _
  have q (U : Field (fine l M)) :
      D.cut.K (B/τ) U V • (density (l.val*B) k U * shiftedWord S x a z (l.val*B) U) =
        ∑ T ∈ S.powerset, w T U * d T := by
    have e (i) : Torus.Y (l.val*B) U (x i) (a i) - z i =
        (Torus.Y (l.val*B) U (x i) (a i) - m i) + shifts x a z D τ B k V i := by
      unfold shifts m
      ring
    simp only [w,d,shiftedWord,e,Finset.prod_add,Finset.mul_sum,Finset.smul_sum,
      ← mul_assoc,smul_mul_assoc]
  unfold windowMean Cut.applyK
  simp_rw [q]
  rw [integral_finsetSum _ h,Finset.sum_div]
  refine sum_congr rfl fun T _ => ?_
  rw [integral_mul_const,mul_div_right_comm]
  rfl

end
end YMCS.Torus.Vacuum.Comparison
