import CloverShellReferenceGrid
/-! Untouched torus centers and exact deterministic normalization for the partially integrated product. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}

def centerList (k : ℤ) (o : Mesh 1) (p : Fin n → Label) (x : Fin n → Site o.sides) :=
  fun i => target (beta 1 o.a) k (p i) (x i)

def rawArray (k : ℤ) (o : Mesh 1) (p : Fin n → Label) (x : Fin n → Site o.sides) :=
  shifted (beta 1 o.a) p x (centerList k o p x)

def softArray (k : ℤ) (o : Mesh 1) (p : Fin n → Label) (x : Fin n → Site o.sides)
    (y : Site o.sides) :=
  expectation (beta 1 o.a) k (relax {y} (beta 1 o.a) (rawArray k o p x)) / (o.a:ℂ)^(3*n)

lemma array_raw (k : ℤ) (o : Mesh 1) (p : Fin n → Label) (x : Fin n → Site o.sides) :
    array o.a k p x x = fun U => rawArray k o p x U / (o.a:ℂ)^(3*n) := by
  funext U
  rw [array,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,pow_mul]
  rfl

theorem soft_error (k : ℤ) (o : Mesh 1) (p : Fin n → Label) (x : Fin n → Site o.sides)
    (y : Site o.sides) :
    o.a^(3*n) * ‖expectation (beta 1 o.a) k (array o.a k p x x) - softArray k o p x y‖ =
      ‖residual y (beta 1 o.a) k (rawArray k o p x)‖ := by
  rw [array_raw,avg_div,softArray,← sub_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg o.pos.le,mul_div_cancel₀ _ (pow_pos o.pos _).ne']
  rfl

end YMCS.Marked.Shell
end
