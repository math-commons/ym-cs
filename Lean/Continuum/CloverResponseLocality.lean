import CloverResponseIsolation
/-! Conditional means depend on the exterior only through the finite collar. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}

lemma patch_split (a : Isolated S T) (β : ℝ) (q : Detached T f) (U W : Field N) :
    patch S (fun V => density β 0 V * f V) (refresh T U W) * density β 0 U =
      patch S (fun V => density β 0 V * f V) U * density β 0 (refresh T U W) := by
  unfold patch
  rw [← integral_mul_const,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun V => ?_)
  dsimp only
  have e : f (refresh S (refresh T U W) V) = f (refresh S U V) := by
    rw [swap_refresh a,q _ _]
  rw [e,mul_right_comm,weight_split a,mul_right_comm]

theorem relax_away (a : Isolated S T) (β : ℝ) (q : Detached T f) :
    Detached T (relax S β f) := by
  intro U W
  have g := patch_split a β (f:=fun _ => 1) (fun _ _ => rfl) U W
  simp only [mul_one] at g
  have b : density β 0 U ≠ 0 := by
    rw [zero_density]
    exact_mod_cast (gauge_pos β U).ne'
  rw [relax,relax,div_eq_div_iff (denominator _ _ _) (denominator _ _ _)]
  apply mul_right_cancel₀ b
  rw [mul_right_comm,patch_split a β q,mul_assoc,mul_comm (density β 0 _),← g]
  ring

end YMCS.Marked.Replicas
end
