import EnergyConnection

/-!
# Two-parameter moment tests as genuine finite-plane quadratic forms
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.Doubling

variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

open Torus
open ThermalBound (Scalar)
open Space Half
open CommonTime (excited invariant Gap)
variable {m : ℕ} {P Q : Plan m} {w : StateWord} {L d e f g : ℝ}
variable {U : Period → E →L[ℂ] E}

def combine (u : ι → ℝ) (X : ι → E) := ∑ i, (u i:ℂ) • X i

def form (A : CommonTime.Flow E) (t : ℝ≥0) (x : E) := (⟪x,A.T t x⟫_ℂ).re

lemma form_zero (A : CommonTime.Flow E) (x : E) : form A 0 x = ‖x‖^2 := by
  rw [form,A.start]
  exact gram_self (fun _ => x) 0

lemma expansion (A : CommonTime.Flow E) (t : ℝ≥0) (u : ι → ℝ) (X : ι → E) :
    form A t (combine u X) =
    ∑ i, ∑ j, u i * u j * (⟪X i,A.T t (X j)⟫_ℂ).re := by
  rw [form,combine,map_sum,sum_inner]
  simp only [map_smul,inner_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc,mul_left_comm]

def height (s : ℝ≥0) (i a : ℕ) := (i • s)/2+a • s

lemma elapsed (s : ℝ≥0) (i n a b : ℕ) :
    height s i b + n • s + height s i a = (i+n+a+b) • s := by
  simp only [height,add_smul]
  conv_rhs => lhs; lhs; lhs; rw [← add_halves (i • s)]
  ac_rfl

def trial (φ : StateWord → E) (w : StateWord) (s : ℝ≥0)
    (u : ι → ℝ) (h k : ι → ℕ) (i j : ℕ) (L : ℝ) :=
  combine u (fun v => φ (word w L (height s i (h v)) (height s j (k v))))

variable [CompleteSpace E]

theorem trial_limit (p : Scalar l r) (a : Action φ U) (g : Theory l A φ)
    (o : 0 < μ) (z : Gap A μ) (q : Room w.data B) (s : ℝ≥0) (u : ι → ℝ)
    (h k : ι → ℕ) (i j n : ℕ) :
    Tendsto (fun L => form A (n • s) (trial φ w s u h k i j L)) atTop
      (𝓝 (test (gram (vectors A φ q s)) u h k (i+n) (j+n))) := by
  simp only [trial,expansion,test]
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
    (entry_limit p a g o z q s (elapsed s i n (h x) (h y))
      (elapsed s j n (k x) (k y))).const_mul _

#print axioms form_zero
#print axioms expansion
#print axioms elapsed
#print axioms trial_limit

end YMCS.Marked.InfiniteBox.Doubling
