import SheetCandidate
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

lemma Recipe.testSheets.identifies (e : r.testSheets R) (hl : 2 ≤ l.val)
    (p : 0 < R) (b : 54*R^3 ≤ r.V) : UniquePrices 4 k := by
  intro f g u v
  have q : DoubleTest f g (shortSet R) (shortSet R) (shortSet R) := by
    intro t m x j y n
    have h : ShortTriple R t x y := ⟨m,j,n⟩
    obtain ⟨J,d,w,z,o⟩ := (e t x y h).choose
    have a := narrow_limit o (u.band hl p b h z w d) (v.band hl p b h z w d)
    unfold defect at a
    unfold SameDefect
    linarith only [a]
  exact q.global (u.traced (by norm_num)) (v.traced (by norm_num))
    u.1 v.1 (short_ok p) (short_ok p) (short_ok p)

theorem Recipe.testSheets.suffices_for_limit (e : r.testSheets R) (hl : 2 ≤ l.val)
    (p : 0 < R) (b : 54*R^3 ≤ r.V) (s : CanonicalPrices k) : PartitionLimit k := by
  have q : (0:ℝ) < 4 := by norm_num
  obtain ⟨_,u⟩ := s.has q
  intro R' g j v
  exact ((e.identifies hl p b).true_limit s q u).partition q j v

end
end YMCS.Torus.ObservationGrid
