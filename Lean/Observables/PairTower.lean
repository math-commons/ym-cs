import PairEssential

/-!
# Each dyadic multiple of the sharp mass is an essential transfer energy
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

variable [CompleteSpace E]

def value (t : ℝ≥0) (m : ℝ) := exp (-(t:ℝ)*m)

lemma range (i : 0 < t) (j : 0 < μ) : 0 < value t μ ∧ value t μ < 1 := by
  have p : 0 < (t:ℝ) := i
  exact ⟨exp_pos _,exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos p) j)⟩

lemma doubled (t : ℝ≥0) (m : ℝ) : value t (2*m) = value t m ^ 2 := by
  rw [value,value,sq,← exp_add]
  congr 1
  ring

theorem dyadic (p : Scalar l r) (g : Theory l A φ) (i : 0 < t) (j : 0 < μ)
    (h : Approx A t (value t μ)) (n : ℕ) : Approx A t (value t (2^n*μ)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨a,b⟩ := range i (show 0 < 2^n*μ by positivity)
    rw [pow_succ',mul_assoc,doubled]
    exact squared p g a.le b.le ih

theorem tower (p : Scalar l r) (g : Theory l A φ) (h : Survives l)
    (i : 0 < t) (n : ℕ) : Essential A t (value t (2^n*Mass.gap l)) := by
  have j := (Mass.exact_gap p h g).1
  obtain ⟨a,b⟩ := range i (show 0 < 2^n*Mass.gap l by positivity)
  exact essential p g a.le b (dyadic p g i j (edge p g h i) n)

theorem zero_iff (p : Scalar l r) (g : Theory l A φ) (i : 0 < t) :
    Essential A t 0 ↔ Survives l := by
  constructor
  · intro h
    obtain ⟨x,e,b,_,_⟩ := h 0 isCompactOperator_zero 1 one_pos
    exact g.active.mp ⟨x,e,norm_ne_zero_iff.mp (b.trans_ne one_ne_zero)⟩
  intro h
  refine essential p g le_rfl zero_lt_one fun ε e => ?_
  obtain ⟨x,_,b,u⟩ := (Doubling.high_iff p g).mpr h t i ε e
  exact ⟨x,b,by simpa [deviation] using u⟩

#print axioms range
#print axioms doubled
#print axioms dyadic
#print axioms tower
#print axioms zero_iff

end YMCS.Marked.InfiniteBox.SpectralPair
