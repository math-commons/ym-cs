import CloverShellStepCap
/-! Dyadic inverse-distance gain for the mixed moments on all sufficiently fine grids supporting the reflection. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical ComplexOrder
open Half Reversal LinkRP
variable {r : ℕ} {e : (N 2).val = r+1+r+1} {u v w : ℤ}
variable {F G H : Field N → ℂ}
variable {p : Fin n → Label} {x : Fin n → Site N}
variable {m : ℕ} {q : Fin m → Label} {y : Fin m → Site N}
variable {A B C : ℝ}
variable {L : Period} {o : Mesh 1}

theorem signed_step (k : ℤ) (l : L ∈ sizes) :
    ∃ B A δ : ℝ, 0 < B ∧ 0 < A ∧ 0 < δ ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        stepCap k o n m (2 * localPrice k B A δ o (n+n) * localPrice k B A δ o (m+m)) := by
  obtain ⟨B,A,δ,v,b,d,t⟩ := local_moment k l
  refine ⟨B,A,δ,v,b,d,?_⟩
  filter_upwards [t] with o h n m i j
  exact from_caps (h (n+n) (by omega)) (h (m+m) (by omega))

theorem pure_step (l : L ∈ sizes) (i : 1 ≤ n) (j : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L, stepCap 0 o n m C := by
  obtain ⟨B,A,_,_,t⟩ := pure_moment l
  let w (i : ℕ) := momentBound 1 (2*B) A (i+i)
  refine ⟨|2*w n*w m|+1,by positivity,?_⟩
  filter_upwards [t] with o h r e p x q y u s w₁ w₂
  have v : stepCap 0 o n m (2*w n*w m) :=
    from_caps (h (n+n) (by omega)) (h (m+m) (by omega))
  exact (v r e p x q y u s w₁ w₂).trans ((le_abs_self _).trans (lt_add_one _).le)

end YMCS.Marked.Shell
end
