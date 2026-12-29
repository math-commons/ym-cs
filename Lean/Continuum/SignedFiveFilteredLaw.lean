import SignedFiveCoreDiscard
/-! A signed law evaluated with its own retained mass. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

open MarkFlow Torus.Vacuum.Forest
variable {M : Shape} {o : ℕ+} {τ θ : ℝ}
variable {X : Comparison.Test N}

def weigh (β : ℝ) (k : ℤ) (X : Comparison.Test N) (F : Field N → ℂ) :=
  Torus.expectation β k (fun U => F U * (X.w U:ℂ))

def weighedZ (β : ℝ) (k : ℤ) (X : Comparison.Test N) :=
  weigh β k X (fun _ => 1)

def filteredLaw (β : ℝ) (k : ℤ) (X : Comparison.Test N) (F : Field N → ℂ) :=
  weigh β k X F / weighedZ β k X

lemma filtered_div (β : ℝ) (k : ℤ) (X : Comparison.Test N) :
    HomDiv (filteredLaw β k X) := by
  intro F z
  simp only [filteredLaw,weigh,div_mul_eq_mul_div,expect_div,div_right_comm _ z]

lemma weigh_split (β : ℝ) (k : ℤ) (X : Comparison.Test N) (b : Measurable F)
    (a : ∀ U, ‖F U‖ ≤ 1) :
    Torus.expectation β k F - weigh β k X F = weigh β k X.rest F := by
  rw [weigh,weigh,Torus.expectation,Torus.expectation,Torus.expectation,← sub_div,
    ← integral_sub (integ β k b a) (with_weight _ _ X b a)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [Comparison.Test.rest,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end YMCS.Marked.Shell.LocalPhase
end
