import MirrorComparison
/-!
# Larger polynomial volumes at fixed cutoff order, with the improved signed price
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

open Layer MomentCap
variable {m n : ℕ} {α : ℝ}
variable {I : Type} {f : Filter I} {W : I → Shape} {b : I → ℝ}

def slack (α : ℝ) (m n : ℕ) := 189 + 8*(m:ℝ) - 4*(n:ℝ) - α

lemma sufficient (a : 0 < slack α m n) (k : ℤ) (D C : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∀ N : Shape, log (BulkFree.volume N) ≤ C + α*log β →
      request n β + budgetAt N k D β ≤ margin β k * radiusAt m β := by
  let δ := slack α m n / 2
  have p : 0 < δ := half_pos a
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventually_ge_atTop ((k.natAbs:ℝ)*curvatureCost*(200+8*(m:ℝ))/δ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((flatCost k D + C)/δ))]
    with β e v u N g
  have h := (div_le_iff₀ p).mp v
  have z := (div_le_iff₀ p).mp u
  have o : 0 < β := zero_lt_one.trans e
  have j : (200+8*(m:ℝ))*log β - δ*log β ≤ margin β k * radiusAt m β := by
    rw [radiusAt,← mul_div_assoc,le_div_iff₀ o,margin]
    linarith only [mul_le_mul_of_nonneg_right h (Real.log_pos e).le]
  refine le_trans ?_ j
  unfold request budgetAt toll
  push_cast
  unfold δ slack at z ⊢
  linarith only [z,g]

theorem grow (h : Growth W b f α) (k : ℤ) (a : 0 < slack α m n) :
    ∀ᶠ j in f, Layer.Control (W j) (b j) k m n := by
  obtain ⟨D,p⟩ := prices (show (0:ℝ)<1 by norm_num)
  obtain ⟨C,g⟩ := h.size
  filter_upwards [h.even,g,h.grows.eventually (eventually_gt_atTop 1),
    h.grows.eventually (eventually_ge_atTop ((k.natAbs:ℝ)*curvatureCost)),
    h.grows.eventually (Mirror.sufficient a k D C),h.grows.eventually (small_request n)]
    with j e v u w y z
  exact Mirror.control e p u (sub_nonneg.mpr w) (y _ v) z.1 z.2

theorem eighth (h : Growth W b f α) (k : ℤ) (a : α < 221) :
    ∀ᶠ j in f, Layer.Control (W j) (b j) k 8 8 := by
  exact grow h k (by norm_num [slack]; linarith)

#print axioms sufficient
#print axioms grow
#print axioms eighth

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
