import PeakCurrentRelative
/-!
# Actual finite increments and the covariant first variation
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

theorem Moved.increment (p : Moved U W d) (a : Cap U r) (i : Axis) (x : Site M) :
    ‖(raw W-raw U-rawCurl U (spin U W)) i x‖ ≤ 4*d*r^2+6*d^2 := by
  let j := i+1
  let k := i+2
  let F (j k : Axis) := spin U W j x + direct U j (spin U W k) x
  let T (j k : Axis) := sine (changeSide U W x j k)
  have q₀ : rawCurl U (spin U W) i x = F j k - F k j := by
    unfold rawCurl Shift.curl Shift.D F j k
    simp only [inv_one,one_smul,Pi.sub_apply]
    abel
  have z : ‖raw W i x - raw U i x - (T j k - T k j)‖ ≤ 4*d*r^2+4*d^2 := by
    rw [raw_at,raw_at,change_face U W]
    exact sine_relative (p.side_le x j k) (p.side_le x k j) (a x j k)
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,q₀]
  have eq (v : Colour.Triple) : v-(F j k-F k j) =
      (v-(T j k-T k j)) + ((T j k-F j k)-(T k j-F k j)) := by abel
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add z ((norm_sub_le _ _).trans
    (add_le_add (p.piece x j k) (p.piece x k j)))).trans_eq (by ring))

#print axioms Moved.increment

end YMCS.Peak.Lattice
