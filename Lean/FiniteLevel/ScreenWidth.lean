import ScreenProfiles
/-!
# How much growth of volume is allowed by the prescribed cutoff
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

def room (α : ℝ) (m n : ℕ) := 180 + 8*(m:ℝ) - 4*(n:ℝ) - 55*α

lemma allowance (v : 0 < room α m n) (k : ℤ) (D C : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∀ N : Shape, log (BulkFree.volume N) ≤ C + α*log β →
      request n β + need N β k D ≤ margin β k * radiusAt m β := by
  let δ := room α m n / 2
  have p : 0 < δ := half_pos v
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventually_ge_atTop ((k.natAbs:ℝ)*curvatureCost*(200+8*(m:ℝ))/δ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((constantTax k D + 55*C)/δ))]
    with β a e u
  intro N g
  have h := (div_le_iff₀ p).mp e
  have z := (div_le_iff₀ p).mp u
  have b : 0 < β := zero_lt_one.trans a
  have d : (200+8*(m:ℝ))*log β - δ*log β ≤ margin β k * radiusAt m β := by
    rw [radiusAt,← mul_div_assoc,le_div_iff₀ b,margin]
    linarith only [mul_le_mul_of_nonneg_right h (Real.log_pos a).le]
  refine le_trans ?_ d
  unfold request need
  push_cast
  unfold δ room at z ⊢
  linarith only [z,g]

lemma eighth_room (a : α < 212/55) : 0 < room α 8 8 := by
  norm_num [room]
  linarith

lemma room_exists (α : ℝ) (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ 0 < room α m m := by
  obtain ⟨q,h⟩ := exists_nat_gt (55*α)
  refine ⟨n+q,by omega,?_⟩
  unfold room
  push_cast
  linarith [show (0:ℝ) ≤ n by positivity,show (0:ℝ) ≤ q by positivity]

#print axioms allowance
#print axioms eighth_room
#print axioms room_exists

end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
