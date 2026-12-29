import TwinSaving
/-!
# Only an increment at a largest projected energy can obstruct the test
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

open Prediction


def Peak (n : ℕ) (a : ℕ → ℝ) (j : ℕ) := j < n ∧ ∀ i ≤ n, a i ≤ a j

lemma at_peak {a b : ℕ → ℝ} {C X L : ℝ} (h : X ≤ L)
    (end₀ : a n ≤ X) (save : ∀ j < n, a j ≤ X+C*(b j-a j))
    (p : 0 ≤ C) (u : ∀ j, Peak n a j → C*(b j-a (j+1)) ≤ L-X) :
    ∀ i ≤ n, a i ≤ L := by
  obtain ⟨j,hj,high⟩ := Finset.exists_max_image (range (n+1)) a ⟨0,by simp⟩
  have t : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have m : ∀ i ≤ n, a i ≤ a j := fun i y => high i (mem_range.mpr (Nat.lt_succ_of_le y))
  intro i hi
  refine (m i hi).trans ?_
  rcases t.eq_or_lt with rfl|w
  · exact end₀.trans h
  have e := mul_le_mul_of_nonneg_left (sub_le_sub_left (m (j+1) w) (b j)) p
  linarith only [save j w,e,u j ⟨w,m⟩]

def PeakTest (m : ℕ) (S : ℝ) (l : ℕ+) (k : ℤ) (n : ℕ) (β : ℝ) (M : Shape) :=
  ∃ r : ℕ, 0 < r ∧ ∀ j, Peak n (before m l k n β M) j →
    penalty M β r * gain m l k n β M j ≤
      (exp (S/4)-1) * ‖(RegularCover.observed l 1 k n β M).trace‖^2

theorem of_peak (d : EvenBox M) (hb : 0 ≤ β) (hs : 0 ≤ S)
    (p : PeakTest m S l k n β M) :
    TestAt m S (RegularCover.observed l 1 k n β M) := by
  obtain ⟨r,hr,t⟩ := p
  rw [TestAt,← output]
  apply at_peak (b:=after m l k n β M) (C:=penalty M β r)
    (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by positivity)))
    (bound d m l k n β) (fun _ h => depth_uniform l m hr k hb M h)
    (by unfold penalty; positivity) _ 0 (Nat.zero_le n)
  intro j w
  simpa only [gain,sub_mul,one_mul] using t j w

#print axioms of_peak

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
