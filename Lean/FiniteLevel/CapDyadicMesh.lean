import CapPurity
/-!
# One dyadic mesh for all integer time lengths and all integer aspect parameters
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight

namespace CapSignal
variable {l n m r : ℕ} {c : Free.Span} {C : ℝ} {P : Period → ℝ}


def regularGrid (m : ℕ) : Schedule where
  R := (m:ℝ)+1
  H := 4*(m+1)
  ell := 2
  pos := by positivity
  many := by omega
  grows := by decide

lemma grid_even (m : ℕ) : Even (regularGrid m).H :=
  (show Even (4:ℕ) by decide).mul_right _

lemma grid_spacing (m j : ℕ) : (regularGrid m).spacing j = 1/(4*2^j:ℝ) := by
  simp only [Schedule.spacing,Schedule.count,regularGrid]
  push_cast
  field_simp

lemma grid_coupling (m j : ℕ) : (regularGrid m).coupling j = 16*2^j := by
  rw [Schedule.coupling,grid_spacing,beta,mul_one,div_div_eq_mul_div,div_one]
  ring

lemma scale_large (n : ℕ) : Tendsto (fun m => scale (regularGrid m) n) atTop atTop := by
  have u : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact u.const_mul_atTop (by positivity : 0 < (n:ℝ)+1)

def pairBound (l n m j : ℕ) (C : ℝ) :=
  part (regularGrid m) l n 1 j ^ 2 ≤ C * part (regularGrid m) l n 2 j

def passes (l n : ℕ) (C : ℝ) :=
  ∃ m : ℕ, ∃ᶠ j in atTop, pairBound l n m j C

theorem read_bound (h : passes l n C) (p : Candidate 1 l P) :
    ∃ m : ℕ, Thin.reading (Five.box P (scale (regularGrid m) n)) (aspect n) ≤ C := by
  obtain ⟨m,h⟩ := h
  refine ⟨m,le_of_tendsto_of_frequently (purity_limit _ (grid_even m) n p) ?_⟩
  apply (h.and_eventually (part_positive _ (grid_even m) l n 2)).mono
  exact fun _ w => (div_le_iff₀ w.2).mpr w.1

theorem late_bound (h : ThermalBound.Scalar l r) (j : (r:ℝ) < C) (b : aspect n ≤ 1/2) :
    ∀ᶠ m in atTop, ∀ᶠ i in atTop, pairBound l n m i C := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨_,d,o,v,w⟩ := (AlongTime.Window.standard_iff p).mpr h
  have y := (Thin.reading_limit w o (aspect_pos n) b).comp (scale_large n)
  filter_upwards [y.eventually (gt_mem_nhds (lt_of_le_of_lt (Nat.cast_le.mpr v) j))] with m u
  filter_upwards [(purity_limit _ (grid_even m) n p).eventually (gt_mem_nhds u),
    part_positive _ (grid_even m) l n 2] with i x z
  exact (div_lt_iff₀ z).mp x |>.le

#print axioms grid_even
#print axioms grid_spacing
#print axioms grid_coupling
#print axioms scale_large
#print axioms read_bound
#print axioms late_bound

end CapSignal
end FiveBox
end YMCS.Marked.FiniteLevel
