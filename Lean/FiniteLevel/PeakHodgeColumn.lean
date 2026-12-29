import PeakHodgePairing
/-!
# A directional estimate independent of the number of sites
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]
variable {z D₀ : ℝ} {u : Uniform M}
variable {A₀ : (Axis → Uniform M) → Uniform M} {T₀ : α → (Axis → Uniform M) → Uniform M} {E : ℝ}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)}

theorem Coefficients.column (f : Coefficients P h K) (hh : 0 < h)
    (pos : PositiveExact P h c) (hc : 0 < c) (hk : 0 ≤ K) (i : Axis)
    (d : whole h (channel F) ≤ b) (e : ∀ j, whole h (flatCurl (P F) i j) ≤ b)
    (v : ∀ j, whole h (corrected i F j) ≤ p) (k : Axis) :
    c*whole h (corrected i F k)^2 ≤ 3*((p+b)*b+p*(K*b)) := by
  have u := pos _ (corrected_exact i F)
  rw [f.pair_corrected] at u
  have v₀ := (whole_pos _ _).trans (v k)
  have d₀ := (whole_pos _ _).trans d
  refine (mul_le_mul_of_nonneg_left (single_le_sum
    (f:=fun j => whole h (corrected i F j)^2) (fun _ _ => sq_nonneg _) (mem_univ k)) hc.le).trans
    (u.trans ?_)
  refine le_trans (b:=∑ _j : Axis, ((p+b)*b+p*(K*b))) (sum_le_sum ?_) (by simp [Axis,mul_add])
  intro j _
  have n : whole h (P (sliceField i (channel F)) j) ≤ K*b :=
    ((f j).one_column hh i (channel F)).trans (mul_le_mul_of_nonneg_left d hk)
  rw [sub_eq_add_neg]
  refine add_le_add ((pair_le _ _ _).trans ?_) ((pair_neg_le _ _ _).trans ?_)
  · exact mul_le_mul ((correct_cost _ _ _ _).trans (add_le_add (v j) d)) (e j)
      (whole_pos _ _) (add_nonneg v₀ d₀)
  · exact mul_le_mul (v j) n (whole_pos _ _) v₀

def ellipticCost (c K : ℝ) := 2 + 3*(2+K)/c

theorem column_price (hc : 0 < c) (hk : 0 ≤ K) (hb : 0 ≤ b)
    (e : c*p^2 ≤ 3*((p+b)*b+p*(K*b))) :
    p+b ≤ ellipticCost c K*b := by
  unfold ellipticCost
  have a : 0 ≤ 3*(2+K)/c*b := by positivity
  by_cases d : p ≤ b
  · linarith only [a,d]
  have bp : b < p := lt_of_not_ge d
  have pp := hb.trans_lt bp
  have z : c*p ≤ 3*(2+K)*b := by
    apply le_of_mul_le_mul_right _ pp
    linarith only [e,mul_le_mul_of_nonneg_right bp.le hb]
  have w : p ≤ 3*(2+K)/c*b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm p]
    exact z
  linarith only [w,hb]

#print axioms Coefficients.column
#print axioms column_price

end YMCS.Peak.Lattice
