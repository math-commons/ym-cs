import WilsonBoxPeriods
/-!
# Existence of an unconditional fixed-period regime at every level
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}


def Periods (l : ℕ+) (k : ℕ) (t : ℝ) : Prop :=
    ∀ P : ℝ, ∀ᶠ h : ℕ in atTop, ∀ M : Shape, EvenBox M → roomier M (2*h) →
      Forest.count M ≤ P*((2*h:ℕ):ℝ)^3 →
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ β : ℝ in atTop, Setup l M h β k t θ

theorem all_periods :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
    ∀ k : ℕ, ∃ t, 0 < t ∧ t ≤ 1 ∧ Periods l k t := by
  obtain ⟨_,_,L,_,_,v⟩ := common_window (τ:=1) zero_lt_one
  refine ⟨L,?_⟩
  intro l odd high cap k
  obtain ⟨_,_,_,_,all⟩ := v l odd high cap
  have g : YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.NearZero (fun _ _ => True) :=
    ⟨1,zero_lt_one,fun _ _ _ => ⟨1,zero_lt_one,fun _ _ _ => trivial⟩⟩
  obtain ⟨_,_,j,_,_,w⟩ := all 2 (by decide) (1/4) (by norm_num) le_rfl _ g k
  obtain ⟨t,p,q,raw⟩ := w.raw
  refine ⟨t,p,q,?_⟩
  intro P
  filter_upwards [raw P,eventually_gt_atTop 0] with h r b
  intro M e s c θ a z
  filter_upwards [r M s c θ a z,eventually_ge_atTop 1] with β x y
  exact setup_of_raw (j:=j) w.dilation e b s y a z p q x

#print axioms Periods
#print axioms all_periods
end YMCS.Torus.WilsonLoop.Profile
