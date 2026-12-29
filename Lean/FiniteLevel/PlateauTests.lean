import PlateauIntegrals
/-!
# Sufficient at a single radius and necessary at every sufficiently large radius
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
open FiveBox FiveBox.CapSignal
variable {l : ℕ} {P : Period → ℝ} {A : Schedule}
variable {a b c : ℕ}

def either (A : Schedule) (l r : ℕ) :=
  (∃ᶠ j in atTop, Compare (whole A l j) r) ∨
  (∃ᶠ j in atTop, Compare (cut A l j) r)

def both (A : Schedule) (l r : ℕ) :=
  ∀ᶠ j in atTop, Compare (whole A l j) r ∧ Compare (cut A l j) r

theorem either.sound (w : either A l r) (v : Even A.H) (o : 0 < r) (u : r ≤ n) :
    ThermalBound.Scalar l n := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have y : Pass (Five.box P A.R) r := by
    rcases w with h | h
    · apply (whole_limit A p r).pass
      exact (h.and_eventually (compare_iff (whole_positive A l) o)).mono fun _ g =>
        g.2.mp g.1
    apply (cap_limit A v p r).pass
    exact (h.and_eventually (compare_iff (cut_positive A v l) o)).mono fun _ g =>
      g.2.mp g.1
  exact y.scalar o p A.pos u

theorem both.complete (h : ThermalBound.Scalar l n) :
    ∃ r, 0 < r ∧ r ≤ n ∧ ∀ᶠ R in atTop, ∀ A : Schedule, A.R = R → Even A.H → both A l r := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨z,r,o,u,g⟩ := (AlongTime.Window.standard_iff p).mpr h
  refine ⟨r,o,u,?_⟩
  filter_upwards [strict_limit g o] with R a
  rintro A rfl v
  filter_upwards [(whole_limit A p r).late a,(cap_limit A v p r).late a,
    compare_iff (whole_positive A l) o, compare_iff (cut_positive A v l) o] with _ i j x y
  exact ⟨x.mpr i,y.mpr j⟩

theorem ranked (h : ThermalBound.Scalar l n) :
    ∃ r, 0 < r ∧ r ≤ n ∧ ∀ᶠ m in atTop, both (regularGrid m) l r := by
  obtain ⟨r,o,u,v⟩ := both.complete h
  refine ⟨r,o,u,?_⟩
  have b : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [b.eventually v] with m g
  exact g _ rfl (grid_even m)

#print axioms either.sound
#print axioms both.complete
#print axioms ranked
end YMCS.Marked.FiniteLevel.Plateau
