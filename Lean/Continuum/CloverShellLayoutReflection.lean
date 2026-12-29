import CloverShellLayoutAll
/-! Close the signed reflection estimates with no variation cost and no restriction on repeated sites. -/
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
open scoped ComplexOrder
open Half Reversal LinkRP
variable {A : ℝ}
theorem square_signed (k : ℤ) (o : Mesh 1) (p : Fin n → Label) (x : Fin n → Site o.sides)
    (h : SignedCap k o (n+n) B) : squareCost o.a (beta 1 o.a) k p x ≤ B := by
  rw [squareCost,crossed_array]
  have t := mul_le_mul_of_nonneg_left
    (Complex.re_le_norm (signs p * expectation (beta 1 o.a) k
      (array o.a k (Fin.append p p) (Fin.append x (reflectSite ∘ x)) (Fin.append x (reflectSite ∘ x)))))
    (sq_nonneg (o.a^(3*n)))
  rw [norm_mul,sign_norm,one_mul] at t
  refine t.trans ?_
  rw [array_raw,avg_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg o.pos.le,
    Nat.mul_add,pow_add,← sq,mul_div_cancel₀ _ (pow_pos (pow_pos o.pos _) 2).ne']
  exact h _ _

theorem from_signed {o : Mesh 1} (v : SignedCap k o (n+n) A) (w : SignedCap k o (m+m) B) :
    stepCap k o n m (2*A*B) := by
  intro r e p x q y u j h z
  have g := (beta_pos o).le
  have d := temporal e o.a g k p q j h z
  let T := squareCost (N:=o.sides) o.a (beta 1 o.a) k p
  let t := squareCost o.a (beta 1 o.a) k q y
  have l (x : Fin n → Site o.sides) : T x ≤ A := square_signed k o p x v
  have b : 0 ≤ t := mul_nonneg (sq_nonneg _) (crossed_nn e o.a g k q z)
  have c : t ≤ B := square_signed k o q y w
  have y₀ : 0 ≤ (2:ℤ)^j := by positivity
  have s := h u (by omega) (by omega)
  have hA : 0 ≤ A := (show 0 ≤ T (YMCS.Marked.Shell.later x u) from mul_nonneg (sq_nonneg _) (crossed_nn e o.a g k p s)).trans (l _)
  rw [two_mul]
  exact d.trans (mul_le_mul (add_le_add (l _) (l _)) c b (add_nonneg hA hA))

theorem uniform_step (k : ℤ) (l : L ∈ sizes) (i : 1 ≤ n) (j : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L, stepCap k o n m C := by
  obtain ⟨A,a,v⟩ := all_signed k l (by omega : 0 < n+n)
  obtain ⟨B,b,w⟩ := all_signed k l (by omega : 0 < m+m)
  refine ⟨2*A*B,by positivity,?_⟩
  filter_upwards [v,w] with o u t
  exact from_signed u t

end Unpaired

end YMCS.Marked.Shell
end
