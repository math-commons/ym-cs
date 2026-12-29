import PeakMoveSupport
/-!
# The physical bilinear form of the untransported vacuum energy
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

def pairing (h : ℝ) (F D : Axis → Uniform M) := ∑ i, pair h (F i) (D i)
def form (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (h : ℝ)
    (F D : Axis → Uniform M) := pairing h (P F) D
def SymmetricForm (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (h : ℝ) :=
  ∀ F D, form P h F D = form P h D F
def quadratic (P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (h : ℝ)
    (F : Axis → Uniform M) := form P h F F / 2

lemma pair_sum (hh : 0 < h) (w v : Uniform M) :
    pair h w v = h^3 * ∑ x, ⟪w x,v x⟫ := by
  rw [pair,PiLp.inner_apply,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [physical_at,physical_at,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← sq,mul_pow,Real.sq_sqrt hh.le]
  ring

theorem pairing_sum (hh : 0 < h) (F D : Axis → Uniform M) :
    pairing h F D = h^3 * ∑ i, ∑ x, ⟪F i x,D i x⟫ := by
  simp only [pairing,pair_sum hh,mul_sum]

lemma pairing_add (h : ℝ) (F D E : Axis → Uniform M) :
    pairing h F (D+E) = pairing h F D + pairing h F E := by
  simp only [pairing,pair,Pi.add_apply,map_add,inner_add_right,sum_add_distrib]

lemma pairing_comm (h : ℝ) (F D : Axis → Uniform M) :
    pairing h F D = pairing h D F := by
  unfold pairing pair
  exact sum_congr rfl fun i _ => real_inner_comm _ _

#print axioms pair_sum
#print axioms pairing_sum
#print axioms pairing_add

end YMCS.Peak.Lattice
