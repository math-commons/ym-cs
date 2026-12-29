import FlowDilation
/-!
# A local plaquette obstruction at arbitrarily large physical times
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
variable {d : ℕ → ℝ}

def excessive (l r n m j : ℕ) (β : ℝ) := testPrice r < exp (board l n m j β)

def localTest (l r n : ℕ) (d : ℕ → ℝ) : Prop :=
  ∀ᶠ s in atTop, ∃ᶠ j in atTop, ∀ β ∈ Set.Ioo (base j) (2*base j),
    excessive l r n (timescale s) j β → d s ≤ scaleCost l n (timescale s) j β * log 2

theorem obstruction (o : 0 < r) (w : ThinDisk.index r ≤ n) (a : Diverges d)
    (u : ¬ ThermalBound.Scalar l r) :
    ∃ᶠ s in atTop, ∀ᶠ j in atTop,
      (∀ β, PeriodBand j β → excessive l r n (timescale s) j β) ∧
      ∃ β ∈ Set.Ioo (base j) (2*base j),
        scaleCost l n (timescale s) j β * log 2 < d s := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have v (s : ℕ) : log (testPrice r) ≤ target P n (timescale s) :=
    Real.log_le_log (testPrice_pos r) (exceeds o w p u _ (scale_pos _ _)).le
  refine (cheap (f:=fun s => target P n (timescale s)) a v).mono fun s i => ?_
  change target P n (timescale s) - target P n (stretch (timescale s)) < d s at i
  refine (high o w u (timescale s)).and ?_
  filter_upwards [(endpoint_difference p n (timescale s)).eventually_lt_const i] with j h
  obtain ⟨β,b,e⟩ := witness l n (timescale s) j
  exact ⟨β,b,e.trans_lt h⟩

theorem exact_test (o : 0 < r) (w : ThinDisk.index r ≤ n) (a : Diverges d) :
    localTest l r n d ↔ ThermalBound.Scalar l r := by
  constructor
  · intro t
    by_contra u
    obtain ⟨s,v,e⟩ := ((obstruction o w a u).and_eventually t).exists
    obtain ⟨j,f,g,β,b,y⟩ := (e.and_eventually v).exists
    exact y.not_ge (f β b (g _ (Set.Ioo_subset_Icc_self b)))
  intro h
  have z := low ((index_pos r).trans_le w) h
    (show (r:ℝ) < testPrice r by unfold testPrice; linarith)
  filter_upwards [scale_top.eventually z] with s v
  refine (v.mono fun j g β b t => ?_).frequently
  exact False.elim ((g β (Set.Ioo_subset_Icc_self b)).not_ge (le_of_lt t))

#print axioms obstruction
#print axioms exact_test

end YMCS.Marked.FiniteLevel.Flow
