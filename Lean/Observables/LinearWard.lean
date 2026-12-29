import PatchTests
import CurlRows

/-!
# Charging the quadratic Ward remainder only once for the curl
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Metric Real
open scoped Topology Classical
namespace YMCS.Ward.Curvature
open YMCS.SpatialCost YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.RowSubstitution
open YMCS.Ward
variable {Y J X Z : Type} [PseudoMetricSpace Y] [Finite Y] [PseudoMetricSpace Z] [Finite Z]
variable {p : J → Y} {b : X → Z} {x : Z} {f : Z → Y} {r μ : ℝ} {hr : 0 ≤ r}
variable {F : Series X} {A g : X → Series J} {K B t : ℝ}


structure Split (p : J → Y) (b : X → Z) (x : Z) (f : Z → Y) (hr : 0 ≤ r)
    (A g : X → Series J) (μ K B t : ℝ) : Prop where
  raw : Ward.Data p b x f hr A A μ K t
  big : 1 ≤ B
  grad : ∀ i, cost (w p hr {f (b i)}) (g i) ≤ K*t*exp (μ * dist (b i) x / 6)
  loop : ∀ i, cost (w p hr {f (b i)}) (A i-g i) ≤ K*t*exp (μ * dist (b i) x / 6)*t*B

lemma Split.slots_bound (h : Split p b x f hr A g μ K B t) (hm : 0 ≤ μ)
    (m : X →₀ ℕ) (i : Σ _ : X, ℕ) (hi : i ∈ slots m) :
    let a := K*t*exp (μ * diam (footprint b x m) / 6)
    cost (w p hr {f (b i.1)}) (g i.1) ≤ a ∧
    cost (w p hr {f (b i.1)}) (A i.1 - g i.1) ≤ a*t*B := by
  have ht := h.raw.small
  have hk := h.raw.big
  have hd : dist (b i.1) x ≤ diam (footprint b x m) :=
    dist_le_diam_of_mem (Set.toFinite _).isBounded (lands b x m i hi) (Or.inl rfl)
  have e : K*t*exp (μ * dist (b i.1) x / 6) ≤
      K*t*exp (μ * diam (footprint b x m) / 6) := by gcongr
  exact ⟨(h.grad _).trans e,(h.loop _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e ht.le) (zero_le_one.trans h.big))⟩

lemma Split.pair (h : Split p b x f hr A g μ K B t) (hm : 0 ≤ μ)
    (F : Series X) (m : X →₀ ℕ) (hn : (slots m).card = 2) :
    cost (w p hr {f x}) (block F A m - block F g m) ≤
      B * Ward.factor 3 K t * mass b x F μ m := by
  have ht := h.raw.small
  have hk := h.raw.big
  have hb := h.big
  let a := K*t*exp (μ * diam (footprint b x m) / 6)
  have ha : 0 < a := by unfold a; positivity
  have e := Ward.telescope p hr (slots m) (entry m F) (fun z => A z.1) (fun z => g z.1)
    (b := fun z => f (b z.1)) (a := a) (d := a*t*B) (hit b x f m)
    (fun i hi => (slotBound p b x f hr hm A A h.raw m i hi).1)
    (fun i hi => (h.slots_bound hm m i hi).1)
    (fun i hi => (h.slots_bound hm m i hi).2) ha (by positivity)
  rw [show (slots m).card * (a*t*B) / a = (slots m).card * t * B by field_simp,
    mul_assoc (_ * ‖entry m F‖)] at e
  have z : exp (μ * diam (footprint b x m)/2) *
      (a^(slots m).card * ((slots m).card * t * B)) ≤
      B * Ward.factor 3 K t * exp (μ * diam (footprint b x m)) := by
    rw [← mul_assoc,← mul_assoc,mul_comm _ B,← mul_assoc B, mul_assoc B]
    have v := Ward.one_more (e:=μ * diam (footprint b x m)) hk ht.le
      (show (slots m).card ≤ 3 by omega) (by positivity)
    rw [show (slots m).card + 1 = 3 by omega] at v
    rw [mul_assoc B (Ward.factor 3 K t)]
    exact mul_le_mul_of_nonneg_left v (zero_le_one.trans hb)
  have s := ((mul_le_mul_of_nonneg_right (reduced p b x f hr hm A A h.raw m)
    (by positivity : 0 ≤ a^(slots m).card * ((slots m).card * t * B)))).trans z
  refine (forget p hr (anchored b x f m) _).trans (e.trans ?_)
  rw [mul_right_comm,mass,← mul_assoc (B * _)]
  exact mul_le_mul_of_nonneg_right s (norm_nonneg _)

#print axioms Split.slots_bound
#print axioms Split.pair

end YMCS.Ward.Curvature
