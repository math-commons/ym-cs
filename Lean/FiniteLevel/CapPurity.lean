import CapPanels
/-!
# Convergence of the inverse purity using the order-eight signed cutoff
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

open SiteCut LocalDet Vacuum.Forest SiteCut.MomentCap

def part (B : Schedule) (l n i j : ℕ) :=
  (capped (B.lattice (panel n i) j) (B.coupling j) l
    (ramp (radiusAt 8 (B.coupling j)))).re

lemma part_positive (B : Schedule) (a : Even B.H) (l n i : ℕ) :
    ∀ᶠ j in atTop, 0 < part B l n i j := by
  have h := B.refinement a (panel n i)
  obtain ⟨D,p⟩ := prices (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C,v⟩ := h.size
  have y : Tendsto (fun j => value (B.lattice (panel n i) j) (B.coupling j) l
      (ramp (radiusAt 8 (B.coupling j)))) atTop (𝓝 1) := by
    refine SiteCut.approach (r:=fun j => radiusAt 8 (B.coupling j)) p h.even h.grows
      ((request_top 0).comp h.grows) ?_ ?_
    · filter_upwards [v,h.grows.eventually (payment (by decide : 0 ≤ 8) l D C)] with j b d
      exact d _ b
    filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with j u
    exact ramp_bad (radius_pos 8 u)
  have w : Tendsto (fun j => (value (B.lattice (panel n i) j) (B.coupling j) l
      (ramp (radiusAt 8 (B.coupling j)))).re) atTop (𝓝 1) :=
    (Complex.continuous_re.tendsto _).comp y
  filter_upwards [B.coupling_top.eventually (eventually_ge_atTop 0),
    w.eventually (lt_mem_nhds zero_lt_one)] with j b u
  rw [value_re _ b] at u
  have q := (strict_trace (B.lattice (panel n i) j) b l).2
  simpa only [part,zero_mul] using (lt_div_iff₀ q).mp u

def invPurity (B : Schedule) (l n j : ℕ) := part B l n 1 j ^ 2 / part B l n 2 j

theorem purity_limit (B : Schedule) (a : Even B.H) (n : ℕ) (p : Candidate 1 l P) :
    Tendsto (invPurity B l n) atTop (𝓝 (Thin.reading (Five.box P (scale B n)) (aspect n))) := by
  have w := (Thin.raw_limit p one_pos B.pos (scale_pos B n) (aspect_pos n)).comp (panel_limit B n)
  have u := (((box_limit B a l (panel n 1)).const_mul 2).sub (box_limit B a l (panel n 2))).rexp
  rw [mul_zero,sub_zero,Real.exp_zero] at u
  have v := w.mul u
  rw [mul_one] at v
  apply v.congr'
  filter_upwards [part_positive B a l n 1,part_positive B a l n 2] with j h k
  simp only [Function.comp_apply,panel_raw,← Real.exp_add]
  convert show exp (2*logs B l j (panel n 1) - logs B l j (panel n 2)) = invPurity B l n j from ?_ using 1
  · congr 1
    ring
  change exp (2*log (part B l n 1 j) - log (part B l n 2 j)) = _
  rw [Real.exp_sub,two_mul,Real.exp_add,Real.exp_log h,Real.exp_log k,invPurity,sq]

#print axioms part_positive
#print axioms purity_limit

end CapSignal
end FiveBox
end YMCS.Marked.FiniteLevel
