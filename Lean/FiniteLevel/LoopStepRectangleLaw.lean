import LoopStepRectangleMesh
/-!
# Closed interval table limits and changes of the perimeter normalization
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Creutz
variable {n r q m : ℕ} {f : ℕ → ℝ} {c b : ℝ}

/-- The interior rectangle readings with the first physical step labeled zero. -/
def Spectral (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ D : ℕ → Beam.Table n, ∀ r, r ≤ n → Tendsto (fun j => (D j).sum r) atTop (𝓝 (f r))

lemma Spectral.rescale (s : Spectral n f) (a : 0 ≤ c) (p : 0 ≤ b) :
    Spectral n (fun r => c * b^r * f r) := by
  obtain ⟨D,h⟩ := s
  let E (j : ℕ) : Beam.Table n :=
    ⟨(D j).label,inferInstance,fun i => c*(D j).c i,fun i => b*(D j).u i,(D j).v,
     fun i => mul_nonneg a ((D j).pos i),fun i => mul_nonneg p ((D j).left i),(D j).right⟩
  refine ⟨E,fun r e => ?_⟩
  have g (j : ℕ) : (E j).sum r = c * b^r * (D j).sum r := by
    rw [Beam.Table.sum,Beam.Table.sum,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp [E]
    rw [mul_pow]
    ring
  simp_rw [g]
  exact (h r e).const_mul _

lemma diff_lim {D : ℕ → Beam.Table n}
    (h : ∀ r, r ≤ n → Tendsto (fun j => (D j).sum r) atTop (𝓝 (f r)))
    (e : r+q*m ≤ n) :
    Tendsto (fun j => diff q (D j).sum m r) atTop (𝓝 (diff q f m r)) := by
  induction m generalizing r with
  | zero => exact h r (by omega)
  | succ m ih =>
    rw [Nat.mul_succ] at e
    exact (ih (r:=r+q) (by omega)).sub (ih (r:=r) (by omega))

lemma Spectral.mesh (s : Spectral n f) (e : r+(q+1)*(2*m) ≤ n) :
    0 ≤ diff 1 f (2*m) (r+q*m) ∧
    ((q:ℝ)+1)^(2*m) * diff 1 f (2*m) (r+q*m) ≤ diff (q+1) f (2*m) r := by
  have b : r+q*m+1*(2*m) ≤ n := by
    rw [Nat.add_mul,one_mul,show q*(2*m)=q*m*2 by ring] at e
    omega
  obtain ⟨D,h⟩ := s
  refine ⟨ge_of_tendsto (diff_lim h b) (Eventually.of_forall fun j => even_nonneg _ b),?_⟩
  exact le_of_tendsto_of_tendsto ((diff_lim h b).const_mul _) (diff_lim h e)
    (Eventually.of_forall fun j => Creutz.mesh _ e)

end Creutz

end Step

#print axioms Step.Creutz.Spectral.rescale
#print axioms Step.Creutz.diff_lim
#print axioms Step.Creutz.Spectral.mesh

end YMCS.Torus.WilsonLoop.Time
