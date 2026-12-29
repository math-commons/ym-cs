import WilsonArrayPlus
/-!
# Signed real dependencies of thermal curves hold on every measurable energy window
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

variable {U : I → ℝ → ℝ} {R : I → FiniteMeasure ℝ}


def amount (ρ : FiniteMeasure ℝ) (B : Set ℝ) : ℝ := ρ B

lemma amount_pos (ρ : FiniteMeasure ℝ) (B : Set ℝ) : 0 ≤ amount ρ B :=
  NNReal.coe_nonneg _

omit [Fintype I] in
lemma amount_weighted (x : I → ℝ≥0) (B : Set ℝ) (a : Finset I) :
    amount (∑ i ∈ a, x i • R i) B = ∑ i ∈ a, (x i:ℝ) * amount (R i) B := by
  unfold amount
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a h ih =>
    simp only [sum_insert h,FiniteMeasure.coeFn_add,Pi.add_apply,NNReal.coe_add,
      FiniteMeasure.coeFn_smul,Pi.smul_apply,smul_eq_mul,NNReal.coe_mul,ih]

lemma separate (x y : I → ℝ) :
    ∑ i, x i*y i = 0 ↔
    ∑ i, ((x i).toNNReal:ℝ)*y i = ∑ i, ((-x i).toNNReal:ℝ)*y i := by
  conv_rhs => rw [← sub_eq_zero,← sum_sub_distrib]
  have r (i : I) : ((x i).toNNReal:ℝ)*y i - ((-x i).toNNReal:ℝ)*y i = x i*y i := by
    rw [← sub_mul,Real.coe_toNNReal',Real.coe_toNNReal']
    rcases le_total (x i) 0 with y|y
    · rw [max_eq_right y,max_eq_left (neg_nonneg.mpr y),zero_sub,neg_neg]
    rw [max_eq_left y,max_eq_right (neg_nonpos.mpr y),sub_zero]
  simp_rw [r]

theorem vanish_real (p : ∀ i, Laplace (R i) (U i)) (x : I → ℝ)
    (e : ∀ t ∈ interval, ∑ i, x i * U i t = 0) (B : Set ℝ) :
    ∑ i, x i * amount (R i) B = 0 := by
  have u := Laplace.weighted p (fun i => (x i).toNNReal) univ
  have v := Laplace.weighted p (fun i => (-x i).toNNReal) univ
  have r := (u.congr (H:=fun t => ∑ i, ((-x i).toNNReal:ℝ) * U i t)
    (fun t h => (separate x (fun i => U i t)).mp (e t h))).unique v
  apply (separate x (fun i => amount (R i) B)).mpr
  simpa only [amount_weighted] using congrArg (fun ρ => amount ρ B) r

#print axioms amount
#print axioms amount_pos
#print axioms amount_weighted
#print axioms separate
#print axioms vanish_real
end YMCS.Torus.WilsonLoop.Profile.Quadrature
