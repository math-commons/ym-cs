import PeakLocalMass
/-!
# A common physical margin for the force and the mass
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

def pairShift (U : Field M) (n : ℕ) (i j : Axis) (v : Uniform M) :=
  let J := box (direct U) n
  direct U i (direct U j (J (J v)))

lemma Width.h_le (w : Width U h t n) (hh : 0 < h) : h ≤ 2*t := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast w.pos
  exact (le_mul_of_one_le_left hh.le hn).trans w.high

lemma Width.move_pair (w : Width U h t n) (hh : 0 < h) (f : Budget U h C)
    (R : ℝ) (i j : Axis) (v : Uniform M) :
    C R (pairShift U n i j v) ≤ C (R+16*t) v := by
  let B := box (direct U) n
  refine (f.move R i (direct U j (B (B v)))).trans
    ((f.move (R+h) j (B (B v))).trans
    ((f.box_le hh w.pos _ (B v)).trans
    ((f.box_le hh w.pos _ v).trans (f.enlarge ?_ v))))
  linarith only [w.h_le hh,w.high]

theorem Width.mass_le (w : Width U h t n) (hh : 0 < h) (f : Radial ρ h)
    (R : ℝ) (i : Axis) : mass ρ R (trial U h n i) ≤ mass ρ (R+14*t) (dual U h i) := by
  rw [mass_eq,mass_eq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  let g := f.l2_budget U
  let B := box (direct U) n
  let v := dual U h i
  refine (g.move R i (B (B v))).trans ((g.box_le hh w.pos _ (B v)).trans
    ((g.box_le hh w.pos _ v).trans (g.enlarge ?_ v)))
  linarith only [w.h_le hh,w.high]

theorem Width.force (w : Width U h t n) (hh : 0 < h) (f : Radial ρ h)
    (hb : 0 ≤ b) (a : ∀ x, ρ x ≤ R+16*t → ‖v₀ x‖ ≤ b)
    (hx : ρ x ≤ R) (i j : Axis) : ‖pairShift U n i j v₀ x‖ ≤ b :=
  (fieldSup_of hx _).trans ((w.move_pair hh (f.sup_budget U) _ i j _).trans
    (fieldSup_le hb a))

#print axioms Width.mass_le
#print axioms Width.force

end YMCS.Peak.Lattice
