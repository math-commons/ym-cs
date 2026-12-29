import PeakAnglePair
/-!
# Pointwise control by the four links of the plaquette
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

variable {γ : Frames M} {e : Site M × Axis} {P₀ : List (Axis × Bool)}
variable {v₀ w₀ : Lattice.Uniform M}
open YMCS.Ward.Path
variable {c₀ : ℝ}
theorem link_curl (x : Site M) (i : Axis)
    (p : ∀ j, LinkTest (U (x,j)) (W (x,j)) a)
    (q : ∀ j k, LinkTest (U (Torus.step x j,k)) (W (Torus.step x j,k)) a) :
    ‖raw U i x - rawCurl 1 (colors (Vacuum.coord W)) i x‖ ≤ 58*a^2 := by
  let j := i+1
  let k := i+2
  let A (j k : Axis) := angleVec (W (x,j)) + angleVec (W (Torus.step x j,k))
  have b₀ : rawCurl 1 (colors (Vacuum.coord W)) i x = A j k - A k j := by
    rw [raw_cyclic]
    simp only [delta,jump,Pi.sub_apply,angleVec_at,A,j,k,Torus.step,Prediction.d]
    abel
  have e : Torus.face U x (i+1) (i+2) = side U x j k * 1 * (side U x k j)⁻¹ := by
    unfold side j k Torus.face
    group
  have b (j k : Axis) : op.d (side U x j k) 1 ≤ 2*a ∧ ‖sine (side U x j k)-A j k‖ ≤ 27*a^2 :=
    (p j).pair (q j k)
  have b₁ := sine_relative (r:=0) (f₀:=1) (b j k).1 (b k j).1 (by simp [op.zero])
  have b₂ : sine 1 = 0 := norm_eq_zero.mp (le_antisymm ((sine_size 1).trans_eq (op.zero 1)) (norm_nonneg _))
  rw [b₂,sub_zero] at b₁
  rw [raw_at,e,b₀]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sine (side U x j k)-sine (side U x k j)) _).trans ?_
  rw [sub_sub_sub_comm (sine _)]
  linarith only [b₁,(norm_sub_le _ _).trans (add_le_add (b j k).2 (b k j).2)]

#print axioms link_curl

end YMCS.Peak.Lattice
