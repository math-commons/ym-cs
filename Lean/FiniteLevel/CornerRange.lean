import CornerRankTest
import PackLogGate
/-!
# Any growing threshold in the cubic range detects finite thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace (Padded)
open Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}
variable {P : Period → ℝ} {G : ℕ → Logs}
open Plateau (whole cut)

def Range (L : ℕ) (C : ℝ) := 2 ≤ C ∧ 2^23*C^3 ≤ (L:ℝ)

lemma Range.pos (h : Range L C) : 0 < C := by linarith only [h.1]

lemma Range.pays (h : Range L C) : aspect ⌈C⌉₊ ≤ L := by
  have p : 0 ≤ C := h.pos.le
  have v : ((⌈C⌉₊:ℕ):ℝ)+1 ≤ 2*C := by linarith only [Nat.ceil_lt_add_one p,h.1]
  have u := pow_le_pow_left₀ (by positivity) v 3
  refine (cubic _).trans ?_
  have w : (2:ℝ)^20 * ((⌈C⌉₊:ℝ)+1)^3 ≤ L := by linarith only [u,h.2]
  exact_mod_cast w

lemma Three.mono (g : Three F L C) (h : C ≤ z) : Three F L z :=
  ⟨g.1.trans h,g.2.1.trans h,g.2.2.trans h⟩

def Trial (B : Schedule) (l L : ℕ) (C : ℝ) :=
  (∃ᶠ j in atTop, Compare (whole B l j) L C) ∨
  (∃ᶠ j in atTop, Compare (cut B l j) L C)

lemma lift {D : ℕ → Logs} (p : ∀ s, ∀ᶠ j in atTop, 0 < D j s)
    (h : 0 < L) (c : 0 < C) (e : C ≤ z)
    (g : ∃ᶠ j in atTop, Compare (D j) L C) :
    ∃ᶠ j in atTop, Compare (D j) L z := by
  apply (g.and_eventually ((finite_iff p h c).and (finite_iff p h (c.trans_le e)))).mono
  exact fun _ w => w.2.2.mpr ((w.2.1.mp w.1).mono e)

lemma Trial.mono (w : Trial B l L C) (v : Even B.H) (h : 0 < L) (c : 0 < C)
    (e : C ≤ z) : Trial B l L z :=
  w.imp (lift (Plateau.whole_positive B l) h c e) (lift (Plateau.cut_positive B v l) h c e)

theorem Trial.rank (w : Trial B l L C) (v : Even B.H) (h : Range L C) :
    ThermalBound.Scalar l ⌈C⌉₊ := by
  have u := (aspect_pos _).trans_le h.pays
  have e : C ≤ threshold ⌈C⌉₊ := (Nat.le_ceil C).trans
    (le_add_of_nonneg_right (by norm_num))
  exact Win.scalar (w.mono v u h.pos e) (Nat.ceil_pos.mpr h.pos) h.pays v

#print axioms Range.pays
#print axioms Trial.mono
#print axioms Trial.rank
end YMCS.Marked.FiniteLevel.Corner
