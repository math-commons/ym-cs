import CloverShellSpectator
import CloverResponseOrthogonal
/-! Conditional projection specified entirely by its exterior integrals. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}

structure Projects (S : Set (Site N)) (β : ℝ) (f h : Field N → ℂ) : Prop where
  src : Continuous f
  dst : Continuous h
  fixed : Detached S h
  test : ∀ d : Field N → ℂ, Continuous d → Detached S d →
    expectation β 0 (fun U => f U * d U) = expectation β 0 (fun U => h U * d U)

lemma projects_relax (S : Set (Site N)) (β : ℝ) (b : Continuous f) :
    Projects S β f (relax S β f) :=
  ⟨b,relax_cont S β b,relax_fixed S β f,fun _ c d => test_against S β b c d⟩

lemma projection_power (c : Projects S β f h) (q : 0 ≤ β) :
    power β (fun U => f U - h U) = power β f - power β h := by
  have x : pairing β f h = pairing β h h :=
    c.test _ c.dst.star (conjugate_detached c.fixed)
  have y : pairing β h f = pairing β h h := by
    rw [← pairing_star β f h,x,pairing_star]
  have b : Continuous (fun U => f U - h U) := c.src.sub c.dst
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,← pairing_power q,← pairing_power q,← pairing_power q,
    pairing_left β c.src c.dst b,pairing_right β c.src c.dst c.src,
    pairing_right β c.src c.dst c.dst,x,y,sub_self,sub_zero]

lemma against_residual (c : Projects S β f h) (b : Continuous D) (d : Detached S D) :
    expectation β 0 (fun U => D U * (f U - h U)) = 0 := by
  simp only [sub_mul,mul_comm (D _)]
  rw [avg_sub (f:=fun U => f U * D U) (h:=fun U => h U * D U)
    (c.src.mul b) (c.dst.mul b),c.test D b d,sub_self]

end YMCS.Marked.Shell
end
