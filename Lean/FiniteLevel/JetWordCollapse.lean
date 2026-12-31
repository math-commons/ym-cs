import JetWordDegree
/-!
# Return to the original vertex coefficients
The coefficient of a fixed vertex multiset receives all decompositions
into words. Absolute convergence permits this grouping even at the boundary.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace YMCS.Curvature.WordBound
open Occurrence

variable {α : Type}
abbrev Fiber (m : α →₀ ℕ) := {i : Index α // Background.total counts i = m}

def collapse (p : α → ℕ) (b : ℝ) (d : ℕ) (c : Index α → ℂ) (m : α →₀ ℕ) :=
  ∑' i : Fiber m, power (rebate p b d) i.val * c i.val

def bill (c : Index α → ℂ) (m : α →₀ ℕ) := ∑' i : Fiber m, ‖c i.val‖

variable (p : α → ℕ) {b : ℝ} (d : ℕ) (hb : 1 ≤ b) {c : Index α → ℂ}
  (sc : Summable (fun i => ‖c i‖))

include hb sc in
theorem pay (m : α →₀ ℕ) :
    b^min d (rank p m) * ‖collapse p b d c m‖ ≤ bill c m := by
  have nn := zero_le_one.trans hb
  rw [← Real.norm_of_nonneg (pow_nonneg nn _),← norm_smul,collapse,Complex.real_smul,← tsum_mul_left]
  exact tsum_of_norm_bounded (sc.subtype _).hasSum (fun i => by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg nn _),norm_mul,← mul_assoc]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have h := gain hb p d i.val
    rw [i.property] at h
    exact h)

include hb sc in
theorem cheap (m : α →₀ ℕ) : ‖collapse p b d c m‖ ≤ bill c m :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hb)).trans (pay p d hb sc m)

theorem regroup {u : α → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1) {z : ℂ}
    (h : HasSum (fun i => power (signals p b d u) i * c i) z) :
    HasSum (fun m => power u m * collapse p b d c m) z := by
  refine (h.tsum_fiberwise (Background.total counts)).congr_fun ?_
  intro m
  rw [collapse,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have he : power (signals p b d u) i.val =
      power u (Background.total counts i.val) * power (rebate p b d) i.val :=
    Background.evaluate counts u hu (rebate p b d) i.val
  rw [he,i.property,mul_assoc]

include hb sc in
theorem identify_coeff {F : (α → ℂ) → ℂ}
    (s : ∀ u : α → ℂ, (∀ a, ‖u a‖ ≤ 1) → HasSum (fun i => power (signals p b d u) i * c i) (F u))
    {y : (α →₀ ℕ) → ℂ} (sy : Summable (fun m => ‖y m‖))
    (orig : ∀ u : α → ℂ, (∀ a, ‖u a‖ ≤ 1) → HasSum (fun m => power u m * y m) (F u)) :
    y = collapse p b d c := by
  have t : HasSum (bill c) (∑' i, ‖c i‖) :=
    sc.hasSum.tsum_fiberwise (Background.total counts)
  have sa := Summable.of_nonneg_of_le (fun m => norm_nonneg _) (cheap p d hb sc) t.summable
  have r : Isolation.Vanishes (fun m => y m - collapse p b d c m) := by
    intro u hu
    have f (a) := (hu a).le
    have h := (orig u f).sub (regroup p d f (s u f))
    simpa only [sub_self,mul_sub] using h
  exact funext fun m => sub_eq_zero.mp (Isolation.unique r
    (Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => norm_sub_le _ _) (sy.add sa)) m)

include hb sc in
theorem tail {y : (α →₀ ℕ) → ℂ} (cy : y = collapse p b d c)
    (budget : (∑' i, ‖c i‖) ≤ 1) :
    (∑' m, if d ≤ rank p m then ‖y m‖ else 0) ≤ b⁻¹^d := by
  have t : HasSum (bill c) (∑' i, ‖c i‖) :=
    sc.hasSum.tsum_fiberwise (Background.total counts)
  have pos := zero_lt_one.trans_le hb
  have q (m : α →₀ ℕ) : (if d ≤ rank p m then ‖y m‖ else 0) ≤ b⁻¹^d * bill c m := by
    split
    · next h =>
      rw [cy,inv_pow,le_inv_mul_iff₀ (by positivity)]
      simpa only [min_eq_left h] using pay p d hb sc m
    · exact mul_nonneg (by positivity) (tsum_nonneg fun _ => norm_nonneg _)
  have l := t.mul_left (b⁻¹^d)
  exact ((Summable.of_nonneg_of_le (fun m => by split <;> simp) q l.summable).tsum_le_tsum
    q l.summable).trans (l.tsum_eq.trans_le (mul_le_of_le_one_right (by positivity) budget))

#print axioms tail
end YMCS.Curvature.WordBound
end
