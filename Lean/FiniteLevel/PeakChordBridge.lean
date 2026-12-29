import PeakChordTwo
/-!
# Bridging two fields inside the same plaquette and link bounds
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

structure Chart (U : Field M) (r : ℝ) : Prop where
  links : ∀ e, op.d (U e) 1 ≤ r
  cap : Cap U r

def bridge (U W : Field M) (t : ℝ) : Field M := fun e => chordLink (U e) (W e) t

lemma bridge_zero (U W : Field M) : bridge U W 0 = U := funext fun _ => chord_zero ..
lemma bridge_one (U W : Field M) : bridge U W 1 = W := funext fun _ => chord_one ..

lemma bridge_fixed (U W : Field M) (e : Site M × Axis) (p : W e = U e) (t : ℝ) :
    bridge U W t e = U e := by rw [bridge,p,chord_self]

def side (U : Field M) (x : Site M) (i j : Axis) := U (x,i)*U (Torus.step x i,j)
def gap (U : Field M) (x : Site M) (i j : Axis) := (side U x i j).val-(side U x j i).val

lemma gap_face (U : Field M) (x : Site M) (i j : Axis) :
    ‖gap U x i j‖ = op.d (Torus.face U x i j) 1 := (face_paths U x i j).symm

theorem Chart.bridge_side (p : Chart U r) (q₀ : Chart W r)
    (sm : r ≤ 1/4) (u₀ : Interval s t) (x : Site M) (i j : Axis) :
    ‖(side (bridge U W t) x i j).val - (side (bridge U W s) x i j).val -
      (t-s) • ((side W x i j).val-(side U x i j).val)‖ ≤ 188*(t-s)*r^2 :=
  chordPath_linear ⟨p.links (x,i),q₀.links (x,i)⟩
    ⟨p.links (Torus.step x i,j),q₀.links (Torus.step x i,j)⟩ sm u₀

#print axioms bridge_zero
#print axioms bridge_one
#print axioms bridge_fixed
#print axioms Chart.bridge_side

end YMCS.Peak.Lattice
