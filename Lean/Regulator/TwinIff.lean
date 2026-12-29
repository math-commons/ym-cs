import TwinTest
import TwinOscillation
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

lemma Recipe.validCover.approx (v : r.validCover R) (p : 0 < R) (q : 54*R^3 ≤ r.V)
    (g : ShortTriple R t x y) : NearReads (r.one R t x y) (r.observe R t x y) := by
  obtain ⟨e,w,u⟩ := v
  obtain ⟨σ,j,i⟩ := r.accurate p
  have m := w.add (sheet_error r.V r.charges.2.1 j)
  rw [add_zero] at m
  intro ε h
  filter_upwards [u,i,m.eventually (ge_mem_nhds h),eventually_ge_atTop R⁻¹] with F b s a d n
  obtain ⟨l₁,l₂⟩ := g.room p q d
  have k := (s _ l₁ l₂ n).2.2
  rw [abs_sub_comm] at k
  exact (abs_sub_le _ _ _).trans ((add_le_add (b t x y g n).2 k).trans a)

theorem Recipe.validCover.criterion (v : r.validCover R) (hl : 2 ≤ l.val)
    (p : 0 < R) (q : 54*R^3 ≤ r.V) (s : CanonicalPrices k) :
    PartitionLimit k ↔ r.oneTest R := by
  rw [r.test_iff hl p q s]
  exact ⟨fun w t x y h => (v.approx p q h).iff.mpr (w t x y h),
    fun w t x y h => (v.approx p q h).iff.mp (w t x y h)⟩

end
end YMCS.Torus.ObservationGrid
