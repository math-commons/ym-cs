import FlowBoundary
/-!
# An averaged signed energy and purity test at one explicit aspect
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

def line (C : ℝ) := log 2 * C⁻¹

lemma line_decreases (p : 0 < x) (q : x < y) : line y < line x :=
  mul_lt_mul_of_pos_left (inv_strictAnti₀ p q) span_pos

theorem above (a : 0 < n) (u : ThermalBound.Scalar l r) (v : (r:ℝ) < C) :
    ∀ᶠ m in atTop, ∀ᶠ j in atTop, line C < total l n m j := by
  obtain ⟨b,e,h⟩ := exists_between v
  have g := line_decreases ((Nat.cast_nonneg r).trans_lt e) h
  filter_upwards [low a u e,vanishing a u (sub_pos.mpr g)] with m i z
  filter_upwards [i,z] with j t y
  have f : line b ≤ mass l n m j := mass_lower (fun x q => (t x q).le)
  rw [identity]
  linarith only [f,y]

theorem below (o : 0 < r) (w : ThinDisk.index r ≤ n) (u : ¬ ThermalBound.Scalar l r)
    (p : 0 < C) (v : C < testPrice r) :
    ∃ᶠ s in atTop, ∀ᶠ j in atTop, total l n (timescale s) j < line C := by
  have h := line_decreases p v
  refine (recurrent o w u (constant_diverges (sub_pos.mpr h))).mono fun s z => ?_
  filter_upwards [z,high o w u (timescale s)] with j y a
  have t : mass l n (timescale s) j ≤ line (testPrice r) :=
    mass_upper (testPrice_pos r) fun x q => (a x q).le
  rw [identity]
  linarith only [t,y]

def averageTest (l n : ℕ) (C : ℝ) :=
  ∀ᶠ s in atTop, ∃ᶠ j in atTop, line C ≤ total l n (timescale s) j

theorem average_iff (o : 0 < r) (w : ThinDisk.index r ≤ n) (h : (r:ℝ) < C)
    (v : C < testPrice r) : averageTest l n C ↔ ThermalBound.Scalar l r := by
  constructor
  · intro t
    by_contra u
    obtain ⟨_,y,z⟩ := ((below o w u ((Nat.cast_nonneg _).trans_lt h) v).and_eventually t).exists
    obtain ⟨_,a,b⟩ := (z.and_eventually y).exists
    exact b.not_ge a
  intro t
  exact (scale_top.eventually (above ((index_pos r).trans_le w) t h)).mono
    fun _ e => (e.mono fun _ f => f.le).frequently

#print axioms above
#print axioms below
#print axioms average_iff

end YMCS.Marked.FiniteLevel.Flow
