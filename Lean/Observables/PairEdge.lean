import PairTest
import EssentialThreshold

/-!
# An excluded sharp transfer value improves the decay rate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.SpectralPair

open Doubling
variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

variable {a₀ δ : ℝ}

open Torus
open ThermalBound (Scalar)
open Space Half
open CommonTime (excited invariant Gap)
variable {m : ℕ} {P Q : Plan m} {w : StateWord} {L d e f g : ℝ}
variable {U : Period → E →L[ℂ] E}


lemma halfway (A : CommonTime.Flow E) (t : ℝ≥0) (z : Gap A μ) (h : excited A x) :
    ‖A.T t x‖^2 ≤ exp (-(t:ℝ)*μ)*form A t x := by
  suffices b : ∀ u : ℝ≥0, ‖A.T (u+u) x‖^2 ≤ exp (-(↑(u+u:ℝ≥0):ℝ)*μ)*form A (u+u) x by
    simpa only [add_halves] using b (t/2)
  intro u
  have e : excited A (A.T u x) := fun y f => by rw [← A.symm,f,h _ f]
  have v := pow_le_pow_left₀ (norm_nonneg _) (z _ e u) 2
  rw [mul_pow,← A.law,sq (exp _),← exp_add] at v
  rw [form,twice,NNReal.coe_add,neg_add,add_mul]
  exact v

lemma excluded_edge (h : excited A x) (z : Gap A μ) (e : Away A t (exp (-(t:ℝ)*μ)) δ) :
    ‖A.T t x‖^2 ≤ (exp (-(t:ℝ)*μ)^2-δ^2)*‖x‖^2 := by
  have b := e x
  rw [distance_formula,form,twice] at b
  have j := halfway A t z h
  unfold form at b j
  linarith only [b,j]

lemma room_above (t : ℝ≥0) (μ : ℝ) (i : 0 < δ) :
    ∃ ν : ℝ, μ < ν ∧ exp (-(t:ℝ)*μ)^2-δ^2 < exp (-(t:ℝ)*ν)^2 := by
  have h : Continuous (fun ν : ℝ => exp (-(t:ℝ)*ν)^2) := by fun_prop
  have j := ((h.tendsto μ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi μ))).eventually
    (lt_mem_nhds (show exp (-(t:ℝ)*μ)^2-δ^2 < exp (-(t:ℝ)*μ)^2 from sub_lt_self _ (sq_pos_of_pos i)))
  exact (eventually_mem_nhdsWithin.and j).exists

theorem edge (p : Scalar l r) (g : Theory l A φ) (h : Survives l)
    (i : 0 < t) : Approx A t (exp (-(t:ℝ)*Mass.gap l)) := by
  by_contra w
  obtain ⟨δ,b,_,e⟩ := no_approx w
  obtain ⟨v,z,y⟩ := Mass.exact_gap p h g
  obtain ⟨ν,u,m⟩ := room_above t (Mass.gap l) b
  refine u.not_ge (y ν (gap_from_step p g t i (v.trans u) ?_))
  intro x d
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact (excluded_edge d z e).trans (mul_le_mul_of_nonneg_right m.le (sq_nonneg _))

#print axioms halfway
#print axioms excluded_edge
#print axioms room_above
#print axioms edge

end YMCS.Marked.InfiniteBox.SpectralPair
