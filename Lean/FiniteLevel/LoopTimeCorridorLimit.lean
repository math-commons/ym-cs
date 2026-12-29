import LoopTimeCorridorGuard
/-!
# Uniform finite bounds for any number of Wilson insertions in front of a fixed clover word
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Corridor
variable {i : Index} {f g : Obs i} {d k m q : ℤ}

variable {s : ℝ≥0} {v : Local}

lemma positions (c : Cutoff v s) :
    ∀ᶠ w in BoxControl.fine, Room (v.sites w) (ticks s w) := by
  apply eventually_all.mpr
  intro j
  have a := BoxControl.shrinks.mul_const (5:ℝ)
  rw [zero_mul] at a
  have b := (v.tracks j 2).add a
  rw [add_zero] at b
  filter_upwards [a.eventually_lt (v.tracks j 2) (v.source.upper.2 j),
    b.eventually_lt (InfiniteBox.round_limit (s:ℝ)) (c j)] with w r f
  change w.a * (v.sites w j 2:ℝ) + w.a * 5 < w.a * (ticks s w:ℝ) at f
  rw [← mul_add] at f
  exact ⟨by exact_mod_cast ((mul_lt_mul_iff_right₀ w.pos).mp r).le,
    by exact_mod_cast ((mul_lt_mul_iff_right₀ w.pos).mp f).le⟩

lemma fits_quarter {z : Index → ℤ} {t : ℝ}
    (g : (experiment C).Grows (u : Filter Index))
    (a : (experiment C).At (u : Filter Index) z t) :
    ∀ᶠ i in (u : Filter Index), z i ≤ quarter i := by
  filter_upwards [((a.add a).add (a.add a)).period_lt g] with i b
  change _ < ((Bath.volume i 2).val:ℤ) at b
  rw [size] at b
  unfold quarter
  omega

variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a

theorem eventually_guard (v : Local) :
    ∃ (s : ℝ≥0) (M : ℝ), 1 ≤ M ∧ ∀ᶠ i in (u : Filter Index),
      Frame l (v.fn l i) (quarter i) (ticks s i.2) M := by
  obtain ⟨s,r,c⟩ := exists_cutoff v
  obtain ⟨B,b⟩ := pure a.clovers v
  obtain ⟨D,d⟩ := reflected_bound a.clovers r c
  obtain ⟨E,h⟩ := reflected_bound (v:=v.offset (-1)) a.clovers r c
  let M := max (max 1 B) (max D E)
  have t : 1 ≤ M := le_max_of_le_left (le_max_left _ _)
  refine ⟨s,M,t,?_⟩
  have y := Bath.second.mono_left e
  have j : (experiment C).At u (fun i => ticks s i.2) s :=
    (InfiniteBox.round_limit _).comp y
  filter_upwards [a.timed.grows.thermal,a.timed.grows.positive j (NNReal.coe_pos.mpr r),
    y.eventually (positions c),fits_quarter a.timed.grows j,b,d,h] with i u₀ z p w q g k
  exact guard u₀ (z.trans_le w) p w t (q.trans (le_max_of_le_left (le_max_right _ _)))
    (g.trans (le_max_of_le_right (le_max_left _ _))) (k.trans (le_max_of_le_right (le_max_right _ _)))

theorem all_tapes (v : Local) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ i in (u : Filter Index),
      ∀ (D : ℕ → Spatial (Bath.volume i)) (w : Tape ℤ) (d : ℤ),
        Fits w d → 0 ≤ d → d ≤ quarter i →
          Safe (tr d (read D w * v.fn l i)) ∧ sq l (tr d (read D w * v.fn l i)) ≤ M := by
  obtain ⟨_,M,r,h⟩ := eventually_guard e a v
  refine ⟨M,r,?_⟩
  filter_upwards [h] with i k D w d p q s
  exact ⟨k.move_safe D p q s,k.bound D p q s⟩

end Corridor
end Mixed

#print axioms Mixed.Corridor.positions
#print axioms Mixed.Corridor.fits_quarter
#print axioms Mixed.Corridor.eventually_guard
#print axioms Mixed.Corridor.all_tapes

end YMCS.Torus.WilsonLoop.Time
