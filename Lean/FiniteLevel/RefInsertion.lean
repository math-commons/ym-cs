import RefBridgeCost
/-! Relative comparison with an unconstrained endpoint and a shared prefactor. -/
noncomputable section
namespace YMCS.Wilson.Activity
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I]

variable {Z : Field I → ℂ} {K : I → I → ℂ} {b a : I → ℝ}
    (h : Rule Z K) (m : Budget K b a)
include h m

theorem response (x y : Field I) (hx : ∀ i, ‖x i‖ ≤ b i) :
    Z x ≠ 0 ∧ ‖Z y / Z x - 1‖ ≤ Real.exp (cost a x y univ)-1 := by
  have p := (control h m univ).1 x (fun i => ⟨hx i,by simp⟩)
  have nz := norm_pos_iff.mp p
  refine ⟨nz,?_⟩
  rw [div_sub_one nz,norm_div,div_le_iff₀ p,mul_comm]
  exact perturb h m univ x y hx (by simp)

theorem shared (x y : Field I) (hx : ∀ i, ‖x i‖ ≤ b i)
    {u v f : ℂ} (base : u = f*Z x) (live : v = f*Z y) (nz : u ≠ 0) :
    ‖v / u - 1‖ ≤ Real.exp (cost a x y univ)-1 := by
  have hf : f ≠ 0 := fun e => nz (by rw [base,e,zero_mul])
  rw [live,base,mul_div_mul_left _ _ hf]
  exact (response h m x y hx).2

omit h m in
theorem polynomial {rank : I ↪ ℕ}
    (sym : ∀ i j, K i j = K j i)
    (diag : ∀ i, K i i = 0) (cap : ∀ i j, ‖K i j‖ ≤ 1)
    (d : Budget K b a) (x y : Field I) (hx : ∀ i, ‖x i‖ ≤ b i) :
    let Z := partition (Ordered.pairs rank K)
    Z x ≠ 0 ∧ ‖Z y / Z x - 1‖ ≤ Real.exp (cost a x y univ)-1 :=
  response (rule (Ordered.factors rank K sym diag cap)) d x y hx

#print axioms response
#print axioms shared
#print axioms polynomial

end YMCS.Wilson.Activity
