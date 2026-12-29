import TwinRead
import OrbitShape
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

lemma Recipe.same (g : SharedReturn r.setup r.γ r.D b V) (hb : 0 < b) (p : 0 < R)
    (u : 54*R^3 ≤ r.V) (v : 54*R^3 ≤ V*fraction R) (a : ShortTriple R t x y) :
    NearReads (r.byPeriod t x y) (r.observe R t x y) := by
  obtain ⟨σ,h,j⟩ := g R p
  obtain ⟨w,y,o⟩ := r.accurate p
  have d := mul_pos hb (fraction_pos p)
  have m := (period_error d h (V*fraction R)).add (sheet_error r.V r.charges.2.1 y)
  rw [add_zero] at m
  intro ε e
  filter_upwards [j,o,m.eventually (ge_mem_nhds e),eventually_ge_atTop R⁻¹,higher 5 d]
    with F z l s i k n
  have f := (inv_pos.mpr p).trans_le i
  obtain ⟨L,U⟩ := a.room p v i
  have y₀ := ((z.2 _ L).2 n).compare ((z.2 _ U).2 n) k (twice_count _) f z.1 L.1 (twoFold _)
  have y₁ := y₀.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right U.2 (exp_pos _).le))
  obtain ⟨L',U'⟩ := a.room p u i
  have y₂ := (l _ L' U' n).2.2
  rw [abs_sub_comm] at y₂
  exact (abs_sub_le _ _ _).trans ((add_le_add y₁ y₂).trans s)

theorem Recipe.period_iff (hl : 2 ≤ l.val)
    (g : SharedReturn r.setup r.γ r.D b V) (hb : 0 < b)
    (p : 0 < R) (u : 54*R^3 ≤ r.V) (v : 54*R^3 ≤ V*fraction R) (s : CanonicalPrices k) :
    PartitionLimit k ↔ r.periodTest R := by
  rw [r.test_iff hl p u s]
  exact ⟨fun w t x y h => (Recipe.same g hb p u v h).iff.mpr (w t x y h),
    fun w t x y h => (Recipe.same g hb p u v h).iff.mp (w t x y h)⟩

end
end YMCS.Torus.ObservationGrid
