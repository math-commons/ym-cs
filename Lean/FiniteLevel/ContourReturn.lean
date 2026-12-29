import ContourCompare
/-!
# Returning the large domain to the cap after a bounded number of steps
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

variable {A : ℕ → ℝ → ℝ} {T : ℕ → ℝ} {N d j : ℕ} {R δ s : ℝ}

def radius (R δ : ℝ) : ℕ → ℝ
  | 0 => R
  | a+1 => radius R δ a / 4 + δ

lemma radii (h : 0 ≤ R) (g : 0 ≤ δ) (w : 2*δ ≤ R) (a : ℕ) :
    0 ≤ radius R δ a ∧ radius R δ a ≤ R ∧ radius R δ a ≤ R / 4^a + 2*δ := by
  induction a with
  | zero =>
    rw [radius,pow_zero,div_one]
    exact ⟨h,le_rfl,by linarith⟩
  | succ a ih =>
    rw [radius,pow_succ,← div_div]
    exact ⟨by linarith [ih.1],by linarith [ih.2.1],by linarith [ih.2.2]⟩

structure Return (A : ℕ → ℝ → ℝ) (T : ℕ → ℝ) (N d : ℕ) (R δ s : ℝ) : Prop where
  nn : 0 ≤ R
  high : 0 ≤ δ
  room : 2*δ ≤ R
  enters : R / 4^d + 2*δ ≤ s
  cap : ∀ i, i ≤ N → ∀ r, 0 ≤ r → r ≤ s → A i r ≤ T i
  bare : ∀ r, 0 ≤ r → r ≤ R → A 0 r ≤ 2 * T 0
  pos : ∀ i, i ≤ N → 0 ≤ T i
  one : ∀ i, i < N → ∀ r, 0 ≤ r → r ≤ R → A (i+1) r ≤ A i (r/4+δ)

namespace Return
variable (p : Return A T N d R δ s)
include p

theorem iterate {j : ℕ} (hj : j ≤ N) (a : ℕ) (ha : a ≤ j) :
    A j R ≤ A (j-a) (radius R δ a) := by
  induction a with
  | zero => rw [Nat.sub_zero,radius]
  | succ a ih =>
    refine (ih (by omega)).trans ?_
    obtain ⟨x,y,_⟩ := radii p.nn p.high p.room a
    rw [show j-a=j-(a+1)+1 by omega,radius]
    exact p.one _ (by omega) _ x y

theorem delay (hj : j ≤ N) : A j R ≤ 2 * T (j-d) := by
  by_cases h : d ≤ j
  · obtain ⟨x,_,z⟩ := radii p.nn p.high p.room d
    exact (p.iterate hj d h).trans ((p.cap _ (by omega) _ x (z.trans p.enters)).trans
      (by linarith only [p.pos (j-d) (by omega)]))
  have t := p.iterate hj j le_rfl
  obtain ⟨x,y,_⟩ := radii p.nn p.high p.room j
  rw [Nat.sub_self] at t
  rw [Nat.sub_eq_zero_of_le (by omega : j ≤ d)]
  exact t.trans (p.bare _ x y)

end Return

#print axioms radii
#print axioms Return.iterate
#print axioms Return.delay

end YMCS.Contour
