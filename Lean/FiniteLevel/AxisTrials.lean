import AxisPair
/-!
# Comparing with each finite Gaussian pair on its own grid
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial

variable {x y p q s t r d z : ℝ} {N n i j m : ℕ}


open Shell XJ.Match.Compatible.Separated
variable {ι : Type} {U : Filter ι} {D : ι → ℝ} {P Q : ι → ℂ}

def FiniteTests (U : Filter ι) (D : ι → ℝ) (P Q : ι → ℂ) :=
  ∃ l A B θ R δ K : ℝ, 2 ≤ l ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 < δ ∧ 1 ≤ K ∧
    ∃ᶠ F : ℝ in atTop, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in U, ∃ N m n : ℕ, N = 8*m*n ∧ 0 < m ∧ 2 ≤ n ∧
        Trial (D x) l F A B θ R δ K ε (P x) (Q x) (gaussian N n)

theorem FiniteTests.realized (c : FiniteTests U D P Q) : Realized 8 U P Q := by
  obtain ⟨l,A,B,θ,R,δ,K,_,_,_,_,_,h,k,run⟩ := c
  refine ⟨R,δ,K,h,k,run.mono fun F z ε r => ?_⟩
  filter_upwards [z ε r] with i hi
  obtain ⟨_,_,_,_,_,_,t,v,a,b,e,_⟩ := hi
  exact ⟨t,v,a,b,e⟩

theorem FiniteTests.lower (c : FiniteTests U D P Q) (d₀ : ∀ᶠ x in U, 0 < D x) :
    ∀ᶠ x in U, threshold/2 ≤ ‖P x‖ := by
  obtain ⟨l,A,B,θ,R,δ,K,e,u,v,t,r,h,k,run⟩ := c
  obtain ⟨F,a,p,b,s⟩ := (run.and_eventually ((eventually_gt_atTop (0:ℝ)).and
    (((decay_zero h).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      ((expense_zero h R (comparisonCost A B θ)).eventually
        (gt_mem_nhds (half_pos threshold_pos)))))).exists
  obtain ⟨ε,q,y⟩ := expense_small s
  filter_upwards [a ε q,d₀] with i j f
  obtain ⟨N,m,n,g,o,hn,j⟩ := j
  have err := (j.first f e p u v t r h b k q.le).trans_lt y
  have low := pair_bound g o (by omega)
  have z := norm_sub_norm_le (gaussian N n) (P i)
  rw [norm_sub_rev] at z
  linarith only [err,low,z]

#print axioms FiniteTests.realized
#print axioms FiniteTests.lower

end YMCS.Marked.FiniteLevel.MixedUV.Axial
