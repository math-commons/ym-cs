import CloverResponseSchwarz
/-! The squared response decreases as more of the central region is integrated out. -/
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

lemma nested (a : S ⊆ T) (q : Detached T h) : Detached S h := by
  intro U V
  have s : refresh T U (refresh S U V) = refresh S U V := by
    funext e
    by_cases b : e.1 ∈ T
    · simp only [refresh,if_pos b]
    · have g : e.1 ∉ S := fun p => b (a p)
      simp only [refresh,if_neg b,if_neg g]
  exact (congrArg h s.symm).trans (q U _)

lemma conjugate_detached (q : Detached S h) : Detached S (fun U => conj (h U)) :=
  fun U V => congrArg (fun c : ℂ => conj c) (q U V)

theorem projection_bound (S : Set (Site N)) (β : ℝ) (b : Continuous f)
    (c : Continuous h) (q : Detached S h)
    (e : expectation β 0 (fun U => f U * conj (h U)) =
      expectation β 0 (fun U => h U * conj (h U))) :
    power β h ≤ power β (relax S β f) := by
  have j : Continuous (fun U => conj (h U)) := c.star
  have v := schwarz β (relax_cont S β b) j
  rw [← test_against S β b j (conjugate_detached q),e,square_power,conj_power] at v
  rcases (power_nn β h).eq_or_lt with z|z
  · exact z.ge.trans (power_nn _ _)
  rw [sq] at v
  exact le_of_mul_le_mul_right v z

theorem monotone (a : S ⊆ T) (β : ℝ) (b : Continuous f) :
    power β (relax T β f) ≤ power β (relax S β f) := by
  have c := relax_cont T β b
  have q := relax_fixed T β f
  exact projection_bound S β b c (nested a q)
    (test_against T β b (h:=fun U => conj (relax T β f U)) c.star (conjugate_detached q))

end YMCS.Marked.Replicas
end
