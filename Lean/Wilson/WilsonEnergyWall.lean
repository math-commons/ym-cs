import WilsonEnergyQuadrature
/-!
# Joint positivity at arbitrary complex times in the open half strip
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

open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ} (L : I → ℕ) (u : I → ℂ)
    (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1))

variable {p q : ℕ} {B : Set ℝ}

variable (r : I → ℂ)


lemma form_sum {A : K → I → I → ℂ} (p : ∀ j, LinkRP.formPositive (A j)) :
    LinkRP.formPositive (fun i j => ∑ k, A k i j) := by
  intro x
  simp only [mul_sum]
  rw [show (∑ i, ∑ j, ∑ k, x i * conj (x j) * A k i j) =
      ∑ k, ∑ i, ∑ j, x i * conj (x j) * A k i j by
    rw [sum_comm (f:=fun k i => ∑ j, x i * conj (x j) * A k i j)]
    exact sum_congr rfl (fun _ _ => sum_comm)]
  exact sum_nonneg (fun k _ => p k x)

lemma split_exp (z w : ℂ) (x : ℝ) :
    Complex.exp ((z+conj w)*x) = Complex.exp (z*x) * conj (Complex.exp (w*x)) := by
  rw [add_mul,Complex.exp_add,← Complex.exp_conj,map_mul,Complex.conj_ofReal]

def zone := {z : ℂ | z.re ∈ Set.Ioo (-(1/4):ℝ) (1/4)}

lemma add_zone {z w : ℂ} (a : z ∈ zone) (b : w ∈ zone) : z + conj w ∈ strip := by
  simp only [zone,strip,interval,Set.mem_setOf_eq,Set.mem_Ioo,Complex.add_re,
    Complex.conj_re] at a b ⊢
  constructor <;> linarith

include g c

theorem piecewise_positive (n : ℕ) :
    LinkRP.formPositive (fun i j =>
      piecewise W g c (L i) (L j) n (r i+conj (r j))) := by
  unfold piecewise
  apply form_sum
  intro k
  simp only [split_exp]
  exact rescale (matrix_positive g c L (binSet_meas k))
    (fun i => Complex.exp (r i * (label k:ℂ)))

theorem kernel_positive (h : ∀ i, r i ∈ zone) :
    LinkRP.formPositive (fun i j => kernel W g c (L i) (L j) (r i+conj (r j))) :=
  Time.Grid.closed_form (f:=atTop) (Eventually.of_forall (piecewise_positive L g c r))
    (fun i j => piecewise_tendsto g c _ _ (add_zone (h i) (h j)))

#print axioms form_sum
#print axioms split_exp
#print axioms add_zone
#print axioms piecewise_positive
#print axioms kernel_positive
end YMCS.Torus.WilsonLoop.Profile.Quadrature
