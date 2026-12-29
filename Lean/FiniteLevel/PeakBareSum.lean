import PeakBareRoots
/-!
# Summing the Wilson variation at the affected face roots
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

def changeError (U W : Field M) (x : Site M) (i : Axis) :=
  defect (Torus.face W x (i+1) (i+2)) - defect (Torus.face U x (i+1) (i+2)) -
    ⟪raw U i x,rawCurl U (spin U W) i x⟫

lemma Moved.changeError_le (p : Moved U W d) (hr : 0 < r) (sm : r ≤ 1)
    (hd : 0 ≤ d) (low : d ≤ 2*r^4) (a : Cap U r) (x : Site M) (i : Axis) :
    changeError U W x i ≤ 442*r^4*d := by
  have w₀ := p.increment a i x
  simp only [Pi.sub_apply,raw_at] at w₀
  rw [changeError,raw_at,sub_le_iff_le_add']
  exact bare_delta hr sm hd low (a x (i+1) (i+2)) (p.face_size x (i+1) (i+2)) w₀

theorem Moved.sum_error (p : Moved U W d) (hr : 0 < r) (sm : r ≤ 1)
    (hd : 0 ≤ d) (low : d ≤ 2*r^4) (a : Cap U r) (e : Agrees T U W) :
    ∑ x, ∑ i, changeError U W x i ≤ 5304*r^4*d*T.card := by
  have eq := sum_subset (f:=fun x => ∑ i, changeError U W x i) (subset_univ (roots T))
    (by
      intro x _ hx
      refine sum_eq_zero fun i _ => ?_
      rw [changeError,e.roots.face_eq hx,e.roots.curl_off _ hx,inner_zero_right,sub_self,sub_zero])
  rw [← eq]
  refine (sum_le_sum fun x _ => sum_le_sum fun i _ =>
    p.changeError_le hr sm hd low a x i).trans ?_
  simp only [sum_const,card_univ,show Fintype.card Axis = 3 by decide,nsmul_eq_mul,Nat.cast_ofNat]
  have t : ((roots T).card:ℝ) ≤ 4*T.card := by exact_mod_cast roots_card T
  linarith only [mul_le_mul_of_nonneg_right t (show 0 ≤ r^4*d by positivity)]

#print axioms Moved.sum_error

end YMCS.Peak.Lattice
