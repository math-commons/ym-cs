import WSignedEigen
/-! Norm convergence of the finite character sums in the closed span. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

namespace SpectralOrder
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Index → E) (a : E)
    (o : ∀ {m n}, m ≠ n → ⟪v m,v n⟫_ℂ = 0)
    (d : ∀ m, ⟪v m,a⟫_ℂ = ⟪v m,v m⟫_ℂ)

include o d

lemma orthogonal_tail (S : Finset Index) (m : Index) (h : m ∈ S) :
    ⟪v m,a - ∑ n ∈ S, v n⟫_ℂ = 0 := by
  rw [inner_sub_right,inner_sum,sum_eq_single_of_mem m h (fun _ _ e => o e.symm),d,sub_self]

lemma exact_tail {y : E} (e : y ∈ Submodule.span ℂ (Set.range v)) :
    ∀ᶠ S : Finset Index in atTop, ⟪y,a - ∑ n ∈ S, v n⟫_ℂ = 0 := by
  induction e using Submodule.span_induction with
  | mem x w =>
    obtain ⟨n,rfl⟩ := w
    filter_upwards [eventually_ge_atTop ({n} : Finset Index)] with S b
    exact orthogonal_tail v a o d S n (b (mem_singleton_self n))
  | zero => simp
  | add _ _ _ _ e f =>
    filter_upwards [e,f] with S j q
    rw [inner_add_left,j,q,add_zero]
  | smul c _ _ e =>
    filter_upwards [e] with S j
    rw [inner_smul_left,j,mul_zero]

theorem expansion (q : a ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure) :
    HasSum v a := by
  change Tendsto (fun S : Finset Index => ∑ i ∈ S, v i) atTop (𝓝 a)
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨y,w,h⟩ := Metric.mem_closure_iff.mp q ε e
  filter_upwards [exact_tail v a o d w] with S z
  let b := a - ∑ n ∈ S, v n
  have j : ⟪b,b⟫_ℂ = ⟪a-y,b⟫_ℂ := by
    rw [show b = a - ∑ n ∈ S, v n from rfl,inner_sub_left,inner_sub_left,z,sum_inner,
      sum_eq_zero (fun n hn => orthogonal_tail v a o d S n hn)]
  have r := norm_inner_le_norm (𝕜:=ℂ) (a-y) b
  rw [← j,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at r
  rw [dist_eq_norm] at h
  rw [dist_comm,dist_eq_norm]
  by_cases f : ‖b‖ = 0
  · exact f.trans_lt e
  rw [sq] at r
  exact (le_of_mul_le_mul_right r (lt_of_le_of_ne (norm_nonneg b) (Ne.symm f))).trans_lt h

#print axioms expansion
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
