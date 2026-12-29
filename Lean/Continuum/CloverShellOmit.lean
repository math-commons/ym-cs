import CloverShellAverage
/-! The exact centered density annihilates every continuous test missing at least one marked tile. -/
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
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}

theorem sweep_zero (b : ∀ j, Continuous (μ j)) (h : Continuous P) (d : Continuous Q)
    (u : (∫ V, μ l V ∂white 1) = 1) (a : skip l Q) {s : List (Fin n)} (e : l ∈ s) :
    (∫ W, sweep μ P s W * Q W ∂white n) = 0 := by
  induction s generalizing Q with
  | nil => simp at e
  | cons i s ih =>
    rw [sweep,center_test i (b i) (sweep_cont b h s) d (average_cont i (b i) d) (fun _ => rfl)]
    by_cases g : l = i
    · subst i
      simp [remove_skip u a]
    exact ih (d.sub (average_cont _ (b i) d)) (keep_skip g _ a) ((List.mem_cons.mp e).resolve_left g)

theorem central_zero (c : Fin n → Site N) (p : 0 ≤ β) (k : ℤ)
    (d : Continuous Q) (a : skip l Q) :
    (∫ W, central c β k W * Q W ∂white n) = 0 :=
  sweep_zero (μ:=marginals c β k) (fun _ => law_cont _ _ _) (law_cont _ _ _) d
    (normalized _ p k) a (by simp)

theorem omitted (k : ℤ) (o : Observation 1 n) (d : Continuous Q) (a : skip l Q) :
    (∫ W, nthLaw k o W * Q W ∂white n) = 0 := by
  simp only [nthLaw,div_mul_eq_mul_div,integral_div,central_zero _ (beta_pos o.grid).le k d a,
    zero_div]

end YMCS.Marked.Shell
end
