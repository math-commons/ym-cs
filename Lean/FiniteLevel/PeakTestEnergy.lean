import PeakTestLimit
/-!
# Energy floor for the entire cyclic sine field, without losing a factor of three
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

theorem raw_energy (U : Field M) : pairing 1 (raw U) (raw U) ≤ 2 * energy U := by
  rw [pairing_sum zero_lt_one,one_pow,one_mul,sum_comm,energy,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [real_inner_self_eq_norm_sq,raw_at,← lie_isometry,← project_sine]
  exact (pow_le_pow_left₀ (norm_nonneg _) (project_le _) 2).trans_eq (wilson_norm _)

def ChartFloor (A₀ : Field M → ℝ) (R c : ℝ) :=
  ∀ U, Chart U R → c * energy U ≤ A₀ U - A₀ 1

lemma pairing_square (t : ℝ) (F : Axis → Uniform M) :
    pairing 1 (t • F) (t • F) = t * (t * pairing 1 F F) := by
  simp only [pairing,pair,Pi.smul_apply,map_smul,real_inner_smul_left,
    real_inner_smul_right,mul_sum]

theorem ChartFloor.lower (f : ChartFloor A₀ R c) (hc : 0 ≤ c)
    (hh : 0 < h) (p : Chart U R) :
    h^4 * (c * pairing 1 (dual U h) (dual U h)) ≤ 2 * (A₀ U - A₀ 1) := by
  have w := mul_le_mul_of_nonneg_left (raw_energy U) hc
  rw [raw_eq _ hh,pairing_square] at w
  linarith only [w,f U p]

#print axioms raw_energy
#print axioms ChartFloor.lower

end YMCS.Peak.Lattice
