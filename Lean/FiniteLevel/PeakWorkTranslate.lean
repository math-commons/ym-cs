import PeakWorkToll
/-!
# Absolute mass of a translated test is bounded by path length times one step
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

theorem oneMass_path {w : Uniform M} (hh : 0 < h)
    (f : ∀ i, oneMass h (delta i w) ≤ b) (q₀ : List (Axis × Bool)) :
    oneMass h (along (direct (blank M)) q₀ w - w) ≤ q₀.length*b := by
  induction q₀ with
  | nil => simp [oneMass,along]
  | cons a q₀ ih =>
    let y := along (direct (blank M)) q₀ w
    have move (x : Site M) (p : oneMass h (jump x w) ≤ b) :
        oneMass h (slide x y - w) ≤ q₀.length*b+b := by
      have eq : slide x y - w = slide x (y-w) + jump x w := by
        funext z
        simp only [Pi.sub_apply,slide,Pi.add_apply,jump]
        abel
      rw [eq]
      refine (oneMass_add hh _ _).trans (add_le_add ?_ p)
      rw [oneMass_slide]
      exact ih
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    obtain ⟨i,d⟩ := a
    cases d
    · change oneMass h (direct (blank M) i y - w) ≤ _
      rw [blank_at]
      exact move _ (f i)
    change oneMass h ((direct (blank M) i).symm y - w) ≤ _
    rw [blank_back]
    exact move _ ((oneMass_reverse h w i).trans_le (f i))

theorem oneMass_correction (hh : 0 < h) (f : ∀ i j, oneMass h (delta i (F j)) ≤ b)
    (p : List (Tap Axis)) :
    oneMass h (correction (direct (blank M)) F p) ≤ Shift.moment p*b := by
  induction p with
  | nil => simp [oneMass,correction,Shift.moment]
  | cons a p ih =>
    change oneMass h (a.weight • (along (direct (blank M)) a.path (F a.input)-F a.input)
      + correction (direct (blank M)) F p) ≤
      (|a.weight| * a.path.length + Shift.moment p)*b
    rw [add_mul,mul_assoc]
    refine (oneMass_add hh _ _).trans (add_le_add ?_ ih)
    rw [oneMass_smul]
    exact mul_le_mul_of_nonneg_left (oneMass_path hh (fun i => f i _) _) (abs_nonneg _)

#print axioms oneMass_path
#print axioms oneMass_correction

end YMCS.Peak.Lattice
