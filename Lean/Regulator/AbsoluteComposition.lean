import Occurrence
import RowSubstitution

open Finset Metric
namespace YMCS.AbsoluteComposition
open AbsoluteSeries Evaluation SpatialCost RowSubstitution
open scoped Classical
noncomputable section
variable {X J Y : Type*} [PseudoMetricSpace Y] [Finite Y]

abbrev Series (X : Type*) := A (X →₀ ℕ)

def slots (m : X →₀ ℕ) : Finset (Σ _ : X, ℕ) :=
  m.support.sigma (fun i => range (m i))

def block (F : Series X) (T : X → Series J) (m : X →₀ ℕ) :=
  atom 0 (entry m F) * ∏ z ∈ slots m, T z.1

def subst (F : Series X) (T : X → Series J) := ∑' m, block F T m

variable (p : J → Y) {r : ℝ} (hr : 0 ≤ r)
  (U : Set Y) (b : X → Y) (F : Series X) (T : X → Series J)

include hr
theorem controls (hb : ∀ i, b i ∈ U) (ht : ∀ i, cost (w p hr {b i}) (T i) ≤ 1) :
    Summable (block F T) ∧
    cost (w p hr U) (subst F T) ≤ Real.exp (r * diam U) * ‖F‖ := by
  have e (m) : cost (w p hr U) (block F T m) ≤ Real.exp (r*diam U) * ‖entry m F‖ :=
    term p hr U (fun z : Σ _ : X, ℕ => b z.1) (fun z => T z.1) (entry m F) (slots m)
      (fun z _ => hb _) (fun z _ => ht _)
  have f := ((absolute F).1.mul_left (Real.exp (r*diam U)))
  have g : Summable (block F T) :=
    f.of_norm_bounded fun m => (boundNorm _ _).trans (e m)
  refine ⟨g,(sumLimit _ g.hasSum f.hasSum (fun _ => by positivity) e).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (absolute F).2 (Real.exp_pos _).le

theorem variation (S : X → Series J) (hb : ∀ i, b i ∈ U)
    {q ε : ℝ} (room : q < 1) (he : 0 ≤ ε)
    (hs : ∀ i, cost (w p hr {b i}) (S i) ≤ q)
    (ht : ∀ i, cost (w p hr {b i}) (T i) ≤ 1)
    (hd : ∀ i, cost (w p hr {b i}) (S i - T i) ≤ ε) :
    cost (w p hr U) (subst F S - subst F T) ≤
      Real.exp (r * diam U) * ‖F‖ * (ε/(1-q)) := by
  have t := (controls p hr U b F T hb ht).1
  have s := (controls p hr U b F S hb (fun i => (hs i).trans room.le)).1
  have f := (((absolute F).1.hasSum.mul_left (Real.exp (r * diam U))).mul_right (ε/(1-q)))
  have pos := sub_pos.mpr room
  refine le_trans (sumLimit (w p hr U) (s.hasSum.sub t.hasSum) f (fun _ => by positivity)
    (fun m => change p hr U (fun z : Σ _ : X, ℕ => b z.1) (fun z => S z.1)
      (fun z => T z.1) (entry m F) (slots m) (fun z _ => hb _) room he
      (fun z _ => hs _) (fun z _ => ht _) (fun z _ => hd _))) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (absolute F).2 (Real.exp_pos _).le) (by positivity)

omit hr in
lemma reads (v : Value (J →₀ ℕ)) (u : Value (X →₀ ℕ))
    (h : ∀ i, evaluate v (T i) = u.atM (Finsupp.single i 1)) (m : X →₀ ℕ) :
    evaluate v (block F T m) = evaluate u (atom m (entry m F)) := by
  have prod (m : X →₀ ℕ) :
      ∏ z ∈ slots m, u.atM (Finsupp.single z.1 1) = u.atM m := by
    let toMul : (X →₀ ℕ) →+ Additive ℂ := {
      toFun := fun m => Additive.ofMul (u.atM m)
      map_zero' := congrArg Additive.ofMul u.zero
      map_add' := fun m n => congrArg Additive.ofMul (u.prod m n) }
    have he : ∑ z ∈ slots m, Finsupp.single z.1 1 = m := by
      simp [slots,sum_sigma]
      exact Finsupp.sum_single m
    have ee := congrArg (fun y => (toMul y).toMul) he
    simp only [map_sum] at ee
    exact ee
  rw [block,map_mul,map_prod]
  simp only [h,prod]
  change test v (atom _ _) * _ = test u (atom _ _)
  rw [basis_eval,basis_eval,v.zero,one_mul,mul_comm]

theorem eval (hb : ∀ i, b i ∈ U) (ht : ∀ i, cost (w p hr {b i}) (T i) ≤ 1)
    (v : Value (J →₀ ℕ)) (u : Value (X →₀ ℕ))
    (h : ∀ i, evaluate v (T i) = u.atM (Finsupp.single i 1)) :
    evaluate v (subst F T) = evaluate u F := by
  have a := (test v).hasSum (controls p hr U b F T hb ht).1.hasSum
  have b' := (test u).hasSum (reconstruct F)
  have e : (fun m => test v (block F T m)) =
    fun m => test u (atom m (entry m F)) := funext (reads _ _ _ _ h)
  rw [e] at a
  exact a.unique b'

end
end YMCS.AbsoluteComposition
