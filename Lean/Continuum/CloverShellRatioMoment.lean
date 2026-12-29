import CloverShellPureSquare
/-! A one-ratio upper bound on every actual signed centered product at any order, including repeated sites. -/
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

def ratioBound (o : Mesh 1) (k : ℤ) (B C : ℝ) (n : ℕ) :=
  let R := ratio o.sides (beta 1 o.a) k
  R^2 * momentBound 1 (2*R*B) C (n+n)

theorem grid_ratio (k : ℤ) (l : L ∈ sizes) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ∀ n : ℕ, 1 ≤ n → ∀ (p : Fin n → Label) (x : Fin n → Site o.sides),
        (o.a^(3*n) * ‖expectation (beta 1 o.a) k (array o.a k p x x)‖)^2 ≤
          ratioBound o k B C n := by
  obtain ⟨B,v,b⟩ := tight k
  obtain ⟨C,u,h⟩ := pure_faces l
  refine ⟨B,C,v,u,?_⟩
  filter_upwards [b L l,h] with o e t n hn p x
  rw [array_raw,avg_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg o.pos.le,
    mul_div_cancel₀ _ (pow_pos o.pos _).ne']
  exact signed_raw (beta_pos o) t k v.le e.1 hn p x

theorem read_ratio (k : ℤ) {X : Samples n} (l : X ∈ separated n) (hn : 1 ≤ n) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ o : Observation 1 n in approach fieldNode X,
      ∀ p : Fin n → Label, (o.grid.a^(3*n) * ‖localRead k p o‖)^2 ≤
        ratioBound o.grid k B C n := by
  obtain ⟨B,C,u,v,t⟩ := grid_ratio k l.1
  refine ⟨B,C,u,v,?_⟩
  filter_upwards [(grid_tends X).eventually t] with o e p
  exact e n hn p o.node

end YMCS.Marked.Shell
end
