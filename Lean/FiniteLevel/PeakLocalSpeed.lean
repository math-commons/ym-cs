import PeakLocalUpper
/-!
# Finite propagation of one local estimate through the ordered average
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

structure Radial (ρ : Site M → ℝ) (h : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  step : ∀ x i, |ρ (Torus.step x i) - ρ x| ≤ h

structure Budget (U : Field M) (h : ℝ) (C : ℝ → Uniform M → ℝ) : Prop where
  enlarge : ∀ {R L}, R ≤ L → ∀ v, C R v ≤ C L v
  move : ∀ R i v, C R (direct U i v) ≤ C (R+h) v
  avg : ∀ {n : ℕ}, 0 < n → ∀ (R b : ℝ) (f : ℕ → Uniform M),
    (∀ k < n, C R (f k) ≤ b) → C R ((n:ℝ)⁻¹ • ∑ k ∈ range n, f k) ≤ b

lemma Budget.power (f : Budget U h C) (R : ℝ) (i : Axis) (v : Uniform M) (n : ℕ) :
    C R (Shift.iterate (direct U i) n v) ≤ C (R + n*h) v := by
  induction n generalizing R with
  | zero => simp [Shift.iterate]
  | succ n ih =>
    refine (f.move R i (Shift.iterate (direct U i) n v)).trans ((ih (R+h)).trans_eq ?_)
    push_cast
    congr 1
    ring

lemma Budget.mean_le (f : Budget U h C) (hh : 0 < h) (hn : 0 < n)
    (R : ℝ) (i : Axis) (v : Uniform M) :
    C R (Shift.mean (direct U i) n v) ≤ C (R + n*h) v := by
  rw [mean_apply]
  refine f.avg hn R _ _ fun k hk => (f.power R i v k).trans (f.enlarge ?_ v)
  gcongr

theorem Budget.box_le (f : Budget U h C) (hh : 0 < h) (hn : 0 < n)
    (R : ℝ) (v : Uniform M) :
    C R (box (direct U) n v) ≤ C (R + 3*(n*h)) v := by
  have aux (z : List Axis) (s : ℝ) :
      C s (sweep (direct U) n z v) ≤ C (s + z.length*(n*h)) v := by
    induction z generalizing s with
    | nil => simp [sweep]
    | cons i z ih =>
      refine (f.mean_le hh hn s i (sweep (direct U) n z v)).trans
        ((ih (s+n*h)).trans_eq ?_)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
  simpa [box,Axis] using aux univ.toList R

#print axioms Budget.box_le

end YMCS.Peak.Lattice
