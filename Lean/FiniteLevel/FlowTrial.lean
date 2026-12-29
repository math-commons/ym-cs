import FlowSwapped
/-!
# Volume-matched insertion tests with a fixed rational allowance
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

def price (r : ℕ) := (r:ℝ)+1/4

def trial (l r : ℕ) : Prop :=
  ∀ᶠ s in atTop, ∃ᶠ j in atTop,
    log 2 * (price r)⁻¹ ≤ ∫ x in (0:ℝ)..log 2,
      numerator l (ThinDisk.index r) (timescale s) j (knob j x) /
        divisor l (ThinDisk.index r) (timescale s) j (knob j x)

lemma price_pos (r : ℕ) : 0 < price r := by unfold price; positivity

theorem trial_iff (o : 0 < r) : trial l r ↔ ThermalBound.Scalar l r := by
  have x := average_iff (l:=l) o le_rfl (show (r:ℝ) < price r by unfold price; linarith)
    (show price r < testPrice r by unfold price testPrice; linarith)
  unfold averageTest total at x
  simp_rw [test_eq] at x
  exact x

def pointwise (l r : ℕ) : Prop :=
  ∀ᶠ s in atTop, ∃ᶠ j in atTop, ∀ β, PeriodBand j β →
    divisor l (ThinDisk.index r) (timescale s) j β ≤
      price r * numerator l (ThinDisk.index r) (timescale s) j β

theorem sufficient (h : pointwise l r) : trial l r := by
  refine h.mono fun s e => e.mono fun j q => ?_
  let n := ThinDisk.index r
  let m := timescale s
  have a := intervalIntegral.integral_mono_on (f:=fun _ => (price r)⁻¹)
    (g:=tested l n m j) (μ:=MeasureTheory.volume) span_pos.le intervalIntegrable_const
    ((tested_cont _ _ _ _).intervalIntegrable _ _) (fun x u => by
      have t : 0 < divisor l n m j (knob j x) := pow_pos (plain_pos _ _ (knob_pos j x).le) _
      rw [test_eq,le_div_iff₀ t,inv_mul_le_iff₀ (price_pos r)]
      exact q _ (knob_in u j))
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero,test_eq] at a
  exact a

theorem plane (o : 0 < r) (h : trial l r) : Constructed l := construct ((trial_iff o).mp h)

theorem gap (o : 0 < r) (h : trial l r) {c : Free.Span} (u : LocalPair.signal l c m) :
    GapAt l r := u.gap ((trial_iff o).mp h)

#print axioms trial_iff
#print axioms sufficient
#print axioms plane
#print axioms gap

end YMCS.Marked.FiniteLevel.Flow
