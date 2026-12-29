import PeakTestProbe
/-!
# First variation at the identity in the product norm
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

lemma curl_scale (E : Axis → Uniform M) (t : ℝ) :
    rawCurl 1 (t • E) = t • rawCurl 1 E := by
  funext i x
  simp only [raw_cyclic,delta,jump,Pi.sub_apply,Pi.smul_apply,smul_sub]

lemma curl_approx (a : ∀ i x, ‖E i x - F i x‖ ≤ t) (i : Axis) (x : Site M) :
    ‖rawCurl 1 E i x - rawCurl 1 F i x‖ ≤ 4*t := by
  have aux (j k : Axis) :
      ‖delta j (E k) x - delta j (F k) x‖ ≤ 2*t := by
    simp only [delta,jump]
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (a k _) (a k _)).trans_eq (two_mul t).symm)
  rw [raw_cyclic,raw_cyclic,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (aux _ _) (aux _ _)).trans_eq (by ring))

theorem Bounded.raw_error (p : Bounded E) (hh : 0 < h) (sm : h ≤ 1) (i : Axis) (x : Site M) :
    ‖raw (testField E h) i x - h^2 • rawCurl 1 E i x‖ ≤ 28*h^4 := by
  have u₀ := (p.test_moved hh sm).increment (blank_chart M 0 le_rfl).cap i x
  simp only [raw,Pi.sub_apply,vacuum_dual,sub_zero] at u₀
  have w₀ := curl_approx (F:=h^2 • E) (p.spin_error h) i x
  rw [curl_scale,Pi.smul_apply,Pi.smul_apply] at w₀
  refine (norm_sub_le_norm_sub_add_norm_sub _ (rawCurl 1 (spin 1 (testField E h)) i x) _).trans ?_
  unfold raw
  linarith only [u₀,w₀,pow_le_pow_of_le_one hh.le sm (show 4 ≤ 6 by decide)]

#print axioms Bounded.raw_error

end YMCS.Peak.Lattice
