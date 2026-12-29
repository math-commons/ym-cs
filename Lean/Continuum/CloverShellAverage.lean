import CloverShellIntrinsic
/-! Average one slot with a normalized complex density. Dependence on every other missing slot remains absent. -/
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

def skip (i : Fin n) (Q : Tiles n → ℂ) := ∀ W V, Q (put i W V) = Q W

def average (i : Fin n) (m : Tiles 1 → ℂ) (Q : Tiles n → ℂ) (W : Tiles n) :=
  ∫ V, m V * Q (put i W V) ∂white 1

lemma put_comm {i j : Fin n} (e : i ≠ j) (W : Tiles n) (U V : Tiles 1) :
    put j (put i W U) V = put i (put j W V) U := by
  funext y
  by_cases a : y.1.1 = i
  · simp [put,a,e]
  simp [put,a]

lemma average_cont (i : Fin n) (b : Continuous M₁) (d : Continuous Q) :
    Continuous (average i M₁ Q) := by
  have a := continuous_parametric_integral_of_continuous (μ:=white 1)
    (f:=fun W V => M₁ V * Q (put i W V))
    ((b.comp continuous_snd).mul (d.comp (put_cont i))) (isCompact_univ (X:=Tiles 1))
  rw [Measure.restrict_univ] at a
  exact a

lemma keep_skip {i j : Fin n} (e : i ≠ j) (m : Tiles 1 → ℂ) (a : skip i Q) :
    skip i (fun W => Q W - average j m Q W) := by
  intro W V
  simp only [average,put_comm e,a _ _]

lemma remove_skip {i : Fin n} (u : (∫ V, M₁ V ∂white 1) = 1) (a : skip i Q) :
    average i M₁ Q = Q := by
  funext W
  simp only [average,a _ _,integral_mul_const,u,one_mul]

end YMCS.Marked.Shell
end
