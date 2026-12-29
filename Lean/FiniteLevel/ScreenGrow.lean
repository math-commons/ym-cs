import ScreenWidth
/-!
# Signed cutoff control on polynomially growing boxes along arbitrary filters
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer
open LocalDet Near Vacuum.Forest MomentCap
variable {β α C D : ℝ} {k : ℤ} {m n : ℕ}
variable {I : Type} {f : Filter I} {W : I → Shape} {b : I → ℝ}

structure Growth (W : I → Shape) (b : I → ℝ) (f : Filter I) (α : ℝ) : Prop where
  even : ∀ᶠ j in f, EvenBox (W j)
  grows : Tendsto b f atTop
  size : ∃ C, ∀ᶠ j in f, log (BulkFree.volume (W j)) ≤ C + α * log (b j)

lemma sufficient_control (d : EvenBox N) (p : Prices 1 D)
    (u : 1 < β) (w : 0 ≤ margin β k)
    (h : request n β + need N β k D ≤ margin β k * radiusAt m β)
    (s : 3 * exp (-(request n β)) ≤ 1/2) (t : residue (request n β) ≤ 1/2) :
    Control N β k m n :=
  ⟨⟨d,u,s,t,fun _ _ j => response d p u.le w h (radius_pos m u) t j⟩,
    fun _ L _ _ z => comparison d p u.le w h (radius_pos m u) t L z⟩

lemma small_request (n : ℕ) : ∀ᶠ β : ℝ in atTop,
    3 * exp (-(request n β)) ≤ 1/2 ∧ residue (request n β) ≤ 1/2 := by
  have g : Tendsto (fun β => 3 * exp (-(request n β))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (request_top n)).const_mul 3
  have u := ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)
  exact (g.eventually u).and ((residue_zero.comp (request_top n)).eventually u)

theorem Growth.control (h : Growth W b f α) (k : ℤ) (a : 0 < room α m n) :
    ∀ᶠ j in f, Control (W j) (b j) k m n := by
  obtain ⟨D,p⟩ := prices (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C,g⟩ := h.size
  filter_upwards [h.even,g,h.grows.eventually (eventually_gt_atTop 1),
    h.grows.eventually (eventually_ge_atTop ((k.natAbs:ℝ)*curvatureCost)),
    h.grows.eventually (allowance a k D C),h.grows.eventually (small_request n)]
    with j e v u w y z
  exact sufficient_control e p u (sub_nonneg.mpr w) (y _ v) z.1 z.2

theorem Growth.arbitrary (h : Growth W b f α) (k : ℤ) (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ ∀ᶠ j in f, Control (W j) (b j) k m m := by
  obtain ⟨m,u,v⟩ := room_exists α n
  exact ⟨m,u,h.control k v⟩

theorem Growth.eighth (h : Growth W b f α) (k : ℤ) (a : α < 212/55) :
    ∀ᶠ j in f, Control (W j) (b j) k 8 8 := h.control k (eighth_room a)

#print axioms sufficient_control
#print axioms Growth.control
#print axioms Growth.arbitrary
#print axioms Growth.eighth

end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
