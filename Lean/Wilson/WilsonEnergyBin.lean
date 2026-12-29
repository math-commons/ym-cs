import WilsonArrayReverse
/-!
# A common finite measurable frequency approximation preserving sign and Laplace prices
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}

variable {D : ∀ n, Atoms n} {μ ν : FiniteMeasure Band} {f : Filter ℕ}
open ProbabilityTheory
variable {ε : ℝ}
variable {H : ℝ → ℝ} {z : ℂ}

variable {E : ∀ n, Atoms n} {α β : FiniteMeasure Band}

variable {ρ σ : FiniteMeasure ℝ}

variable {y : ℝ}


abbrev Bin (n : ℕ) := Fin (n^2+1) × Bool

def rank (n : ℕ) (y : ℝ) : Fin (n^2+1) :=
  ⟨min ⌊y*n⌋₊ (n^2),Nat.lt_succ_of_le (min_le_right _ _)⟩

def bin (n : ℕ) (x : ℝ) : Bin n :=
  (rank n |x|,if x<0 then true else false)

def label (k : Bin n) : ℝ :=
  if k.2 then -((k.1.val:ℝ)/n) else (k.1.val:ℝ)/n

lemma measurable_bin (n : ℕ) : Measurable (bin n) := by
  unfold bin rank
  let k := fun a : ℕ => (⟨min a (n^2),Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n^2+1))
  have h : Measurable (fun x : ℝ => ⌊|x| * n⌋₊) :=
    (measurable_id.abs.mul_const (n:ℝ)).nat_floor
  have v : Measurable (fun x : ℝ => if x < 0 then true else false) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  exact ((measurable_of_countable k).comp h).prodMk v

lemma rank_range (n : ℕ) (p : 0 ≤ y) :
    0 ≤ ((rank n y).val:ℝ)/n ∧ ((rank n y).val:ℝ)/n ≤ y := by
  refine ⟨by positivity,?_⟩
  rcases n.eq_zero_or_pos with rfl|z
  · simpa using p
  have q : (n:ℝ) > 0 := by positivity
  exact (div_le_iff₀ q).mpr
    ((Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity)))

lemma price (n : ℕ) (x t : ℝ) :
    Real.exp (t * label (bin n x)) ≤ 1 + Real.exp (t*x) := by
  suffices h : t * label (bin n x) ≤ 0 ∨ t * label (bin n x) ≤ t*x by
    rcases h with h|h
    · exact (Real.exp_le_one_iff.mpr h).trans (le_add_of_nonneg_right (by positivity))
    exact (Real.exp_le_exp.mpr h).trans (le_add_of_nonneg_left zero_le_one)
  have u := rank_range n (abs_nonneg x)
  unfold label bin
  by_cases h : x < 0
  · simp only [if_pos h,ite_true]
    rw [abs_of_neg h] at u ⊢
    rcases le_total 0 t with b|b
    · exact .inl (mul_nonpos_of_nonneg_of_nonpos b (by linarith [u.1]))
    exact .inr (mul_le_mul_of_nonpos_left (by linarith [u.2]) b)
  simp only [if_neg h,Bool.false_eq_true,ite_false]
  rw [abs_of_nonneg (not_lt.mp h)] at u ⊢
  rcases le_total 0 t with b|b
  · exact .inr (mul_le_mul_of_nonneg_left u.2 b)
  exact .inl (mul_nonpos_of_nonpos_of_nonneg b u.1)

#print axioms measurable_bin
#print axioms rank_range
#print axioms price
end YMCS.Torus.WilsonLoop.Profile.Quadrature
