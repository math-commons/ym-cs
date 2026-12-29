import FlowCompact
/-!
# Under thermal rank the entire moving window is eventually below the integer barrier
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

open ThinDisk

theorem stable_band (a : 0 < n) (h : ThermalBound.Scalar l r) :
    ∃ d : ℕ, 0 < d ∧ d ≤ r ∧ ∀ s : Set ℝ, IsOpen s → (d:ℝ) ∈ s →
      ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ β, PeriodBand j β → exp (board l n m j β) ∈ s := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨_,d,o,v,w⟩ := (AlongTime.Window.standard_iff p).mpr h
  refine ⟨d,o,v,fun s e z => ?_⟩
  have y := Thin.reading_limit w o (aspect_pos n) (thin a)
  obtain ⟨R,t⟩ := eventually_atTop.1 (y.eventually (e.mem_nhds z))
  filter_upwards [(scale_large n).eventually (eventually_ge_atTop R)] with m g
  exact band p n m e fun x b => t _ (g.trans
    (le_mul_of_one_le_left (scale_pos (regularGrid m) n).le b.1))

theorem low (a : 0 < n) (h : ThermalBound.Scalar l r) (u : (r:ℝ) < C) :
    ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ β, PeriodBand j β → exp (board l n m j β) < C := by
  obtain ⟨_,_,e,b⟩ := stable_band a h
  exact b (Set.Iio C) isOpen_Iio ((Nat.cast_le.mpr e).trans_lt u)

def countTest (l n : ℕ) (C : ℝ) :=
  ∃ m, ∃ᶠ j in atTop, ∃ β, PeriodBand j β ∧ exp (board l n m j β) ≤ C

theorem count_iff (o : 0 < r) (w : ThinDisk.index r ≤ n) :
    countTest l n (testPrice r) ↔ ThermalBound.Scalar l r := by
  constructor
  · rintro ⟨m,e⟩
    by_contra h
    obtain ⟨_,⟨_,t,v⟩,u⟩ := (e.and_eventually (high o w h m)).exists
    exact (u _ t).not_ge v
  intro h
  obtain ⟨m,v⟩ := (low ((index_pos r).trans_le w) h
    (show (r:ℝ) < testPrice r by unfold testPrice; linarith)).exists
  refine ⟨m,(v.mono fun j t => ⟨base j,?_,(t _ ?_).le⟩).frequently⟩ <;>
    exact ⟨le_rfl,by linarith [base_pos j]⟩

#print axioms stable_band
#print axioms low
#print axioms count_iff

end YMCS.Marked.FiniteLevel.Flow
