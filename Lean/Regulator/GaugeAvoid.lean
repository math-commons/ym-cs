import GaugePolar
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.Module.Submodule.Union
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

def lin [Fintype I] (A : I → SU) (a : I → ℝ) :=
  ∑ i, a i • (A i).val

lemma avoid_one (h : k < 4) (A : Fin k → SU) :
    Submodule.span ℝ (Set.range (fun i => pair (A i).val)) ≠ ⊤ := by
  intro z
  have a := finrank_le_of_span_eq_top z
  rw [Module.finrank_prod,_root_.Complex.finrank_real_complex,Fintype.card_fin] at a
  omega

/-- Finitely many lists of up to three quaternionic directions.
Select one common fourth direction outside all their real spans. -/
theorem avoid [Finite I] [Nonempty I] (h : k < 4) (A : I → Fin k → SU) :
    ∃ g : SU, ∀ (j : I) (a : Fin k → ℝ) (b : ℝ), b ≠ 0 →
      lin (A j) a + b • g.val ≠ 0 := by
  let W := fun j => Submodule.span ℝ (Set.range (fun i => pair (A j i).val))
  obtain ⟨z,f⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W (fun j => avoid_one h (A j))
  have nz : z ≠ 0 := fun q => f (Classical.arbitrary I) (q ▸ Submodule.zero_mem _)
  obtain ⟨g,d⟩ := polar z nz
  refine ⟨g,fun j a b u e => f j ?_⟩
  have m : pair (lin (A j) a) ∈ W j := by
    rw [lin,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have v : pair g.val ∈ W j := by
    have c : b • g.val = -lin (A j) a := eq_neg_of_add_eq_zero_right e
    rw [← inv_smul_smul₀ u g.val,c,map_smul,map_neg]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _ m)
  rw [← pair_left z,d,map_smul]
  exact Submodule.smul_mem _ _ v

end
end YMCS.Torus.GaugeCover
