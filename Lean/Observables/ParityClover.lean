import FixedTorusFields
import CloverSchwarz

/-!
# A parity-odd entry of the clover reflection matrix

Take the 00 clover at positive time and the 01 clover at the reflected point.
The time coordinate is 2. On a cube of side L the time fractions t and 1-t
give oriented separation 2tL for 0 < t < 1/4. The 01 mean vanishes exactly.
The results in this file require no short-distance expansion.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.ParityClover
open YMCS.Marked YMCS.Marked.LinkRP

def diagonal : Label := ⟨(0,0), le_rfl⟩
def shear : Label := ⟨(0,1), by decide⟩

def labels (p q : Label) : Fin 2 → Label :=
  Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q)

def slot : Fin 1 → Unit := fun _ => ()
def point (t : ℝ) : Unit → Axis → ℝ := fun _ i => if i = 2 then t else 0
def periods (L : ℝ) : Period := fun _ => L
def sites (L t : ℝ) : Samples 2 := joined (periods L) (point t) slot slot

variable {L g t : ℝ}

structure Geometry (L t : ℝ) : Prop where
  side : 0 < L
  time : 0 < t
  short : t < 1/4

lemma Geometry.half (h : Geometry L t) : inHalf (point t) := by
  intro i
  exact ⟨h.time, show t < 1/2 by linarith [h.short]⟩

lemma Geometry.one (h : Geometry L t) :
    (periods L, point t ∘ slot) ∈ separated 1 :=
  ⟨fun _ => h.side, fun _ _ ne => False.elim (ne (Subsingleton.elim _ _))⟩

lemma Geometry.two (h : Geometry L t) : sites L t ∈ separated 2 :=
  joined_separated h.half h.one h.one

/-- The reference cube is the measured cube. -/
def pair (hg : 0 < g) (h : Geometry L t) (k : ℤ) (p q : Label) : ℂ :=
  Continuum.correlation hg k h.side (labels p q) (sites L t)

def mixed (hg : 0 < g) (h : Geometry L t) (k : ℤ) :=
  pair hg h k diagonal shear

/-- Zero shear one-point function at either point, so mixed and shear pairs
are already connected. -/
theorem shear_zero (hg : 0 < g) (h : Geometry L t) (k : ℤ) (x : Axis → ℝ) :
    Continuum.correlation hg k h.side (fun _ : Fin 1 => shear)
      (periods L, fun _ => x) = 0 := by
  exact (Continuum.correlation_unique hg k h.side _
    (Half.off_limit g k h.side (fun _ => shear) (by decide))
    (show (periods L,fun _ => x) ∈ separated 1 from
      ⟨fun _ => h.side, fun _ _ ne => False.elim (ne (Subsingleton.elim _ _))⟩)).symm

theorem pair_neg (hg : 0 < g) (h : Geometry L t) (k : ℤ) (p q : Label) :
    pair hg h (-k) p q = star (pair hg h k p q) := by
  obtain ⟨hb,hf⟩ := (Continuum.correlation_limit hg k h.side (labels p q)).2 _ h.two
  haveI := hb
  exact tendsto_nhds_unique
    ((Continuum.correlation_limit hg (-k) h.side (labels p q)).2 _ h.two).2
    (hf.star.congr fun o => (Reversal.reading_neg g k _ o).symm)

/-- On an axial pair, inversion equals a half turn fixing axis 0 followed
by one translation. The latter half turn changes the sign of just 01. -/
theorem imaginary_lattice {N : Shape} (a β : ℝ) (k : ℤ) (m : ℕ+)
    (x : Fin 2 → Site N) (hx : ∀ j, x j 0 = x 0 0) :
    star (moment a β k m (labels diagonal shear) x) =
      -moment a β k m (labels diagonal shear) x := by
  let v : Site N := fun i => if i = 0 then -x 0 i - 1 - x 0 i else 0
  have eq : (fun j => Half.mirror 0 (x j) + v) = fun j => Reversal.rev (x j) := by
    funext j i
    by_cases e : i = 0
    · subst i
      simp only [Pi.add_apply, Half.mirror, Reversal.rev, v, if_true, hx j]
      abel
    simp [Pi.add_apply, Half.mirror, Reversal.rev, v, e]
  let p := labels diagonal shear
  have s : (∏ j, Half.parity 0 (p j)) = -1 := by
    rw [Fin.prod_univ_two]
    change (1:ℂ) * -1 = -1
    rw [one_mul]
  have r := Half.mirror_moment 0 a β k m p x
  rw [s, neg_one_mul, moment_shift v a β k m p (fun j => Half.mirror 0 (x j)), eq] at r
  rw [Reversal.inverted]
  change _ = -moment a β k m p x
  rw [r, neg_neg]

theorem pair_limit (hg : 0 < g) (h : Geometry L t) (k : ℤ) (p q : Label) :
    Tendsto (fun w => reading g k (labels p q) (observe slot slot w))
      (windows L (periods L) (point t)) (𝓝 (pair hg h k p q)) :=
  ((Continuum.correlation_limit hg k h.side (labels p q)).2 _ h.two).2.comp
    (observe_tendsto slot slot)

theorem imaginary (hg : 0 < g) (h : Geometry L t) (k : ℤ) :
    star (mixed hg h k) = -mixed hg h k := by
  haveI := windows_exist h.side (show periods L ∈ sizes from fun _ => h.side) h.half
  have u := pair_limit hg h k diagonal shear
  refine tendsto_nhds_unique (u.star.congr ?_) u.neg
  intro w
  apply imaginary_lattice
  intro j
  fin_cases j
  · rfl
  change reflectSite (w.node ()) 0 = w.node () 0
  simp [reflectSite, Reversal.rev, Half.mirror]

theorem reversal (hg : 0 < g) (h : Geometry L t) (k : ℤ) :
    mixed hg h (-k) = -mixed hg h k :=
  (pair_neg hg h k _ _).trans (imaginary hg h k)

theorem pure_zero (hg : 0 < g) (h : Geometry L t) : mixed hg h 0 = 0 := by
  have r := reversal hg h 0
  rw [neg_zero] at r
  linear_combination (1/2 : ℂ) * r

def component (b : Bool) := if b then shear else diagonal

/-- Restrict the continuum reflection form to the two time-even insertions. -/
theorem gram_positive (hg : 0 < g) (h : Geometry L t) (k : ℤ) :
    formPositive (fun i j => pair hg h k (component i) (component j)) := by
  let F := fun (n : ℕ) (p : Fin n → Label) => Continuum.correlation hg k h.side p
  have os : OS F := separated_os (k := k) hg h.side (fun _ p =>
    Continuum.correlation_limit hg k h.side p)
  let p := fun (i : Bool) (_ : Fin 1) => component i
  have sign (i : Bool) : signs (p i) = 1 := by
    cases i <;> rw [signs, Fin.prod_univ_one] <;> rfl
  intro c
  have a := os (L := periods L) (fun _ => h.side) h.half (fun _ : Bool => 1)
    p (fun _ => slot) (fun _ => h.one) c
  simp only [weight, sign, mul_one] at a
  exact a

/-- A measured parity-odd response lower bounds the product of the two
ordinary autocorrelations. There is no division by a possibly null norm. -/
theorem response_bound (hg : 0 < g) (h : Geometry L t) (k : ℤ) :
    (mixed hg h k).im ^ 2 ≤
      (pair hg h k diagonal diagonal).re * (pair hg h k shear shear).re := by
  have q : (mixed hg h k).im ^ 2 ≤ ‖mixed hg h k‖ ^ 2 :=
    (sq_le_sq.mpr ((Complex.abs_im_le_norm _).trans (le_abs_self _)))
  exact q.trans (schwarz (gram_positive hg h k) false true)

/-- The conclusion for the existing continuum observables. Even a different
choice of the pure Yang–Mills coupling cannot produce this response. -/
structure Signal (hg : 0 < g) (h : Geometry L t) : Prop where
  negative : (mixed hg h 1).im < 0
  opposite : 0 < (mixed hg h (-1)).im
  distinct : ∀ {g' : ℝ} (hg' : 0 < g'), mixed hg h 1 ≠ mixed hg' h 0
  shear_pos : 0 < (pair hg h 1 shear shear).re
  diagonal_pos : 0 < (pair hg h 1 diagonal diagonal).re

theorem signal_of_negative (hg : 0 < g) (h : Geometry L t)
    (neg : (mixed hg h 1).im < 0) : Signal hg h := by
  have pos := (sq_pos_of_neg neg).trans_le (response_bound hg h 1)
  have dn : 0 ≤ (pair hg h 1 diagonal diagonal).re :=
    (Complex.nonneg_iff.mp (diag_pos (gram_positive hg h 1) false)).1
  have sn : 0 ≤ (pair hg h 1 shear shear).re :=
    (Complex.nonneg_iff.mp (diag_pos (gram_positive hg h 1) true)).1
  refine ⟨neg, ?_, ?_, ?_, ?_⟩
  · rw [reversal, Complex.neg_im]
    exact neg_pos.mpr neg
  · intro g' hg' e
    rw [e, pure_zero, Complex.zero_im] at neg
    exact lt_irrefl _ neg
  · exact lt_of_not_ge fun le => (not_le_of_gt pos) (mul_nonpos_of_nonneg_of_nonpos dn le)
  · exact lt_of_not_ge fun le => (not_le_of_gt pos) (mul_nonpos_of_nonpos_of_nonneg le sn)

#print axioms shear_zero
#print axioms imaginary_lattice
#print axioms reversal
#print axioms pure_zero
#print axioms response_bound
#print axioms signal_of_negative

end YMCS.Torus.ParityClover
end
