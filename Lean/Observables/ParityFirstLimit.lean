import ParityFirstPrice
/-!
# Removing the entire first connected contribution in the continuum limit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)


variable {v : ℕ+} {m : ℝ} {u w : ℕ}

variable {S r hL}
variable (o : ∀ w, First S r hL g v m u w)

theorem first_vanish (hg : 0 < g) (hl : 2 ≤ l.val) (small : L*g/4 ≤ 1)
    (hm : 0 ≤ m) :
    Tendsto (fun w => (o w).connected) atTop (𝓝 0) ∧
    Tendsto (fun w => (o w).direct) atTop (𝓝 0) ∧
    Tendsto (fun w => (clusterSample (separationIndex v l u) (meshIndex l (w+1)) hL g).read -
      (o w).product) atTop (𝓝 0) := by
  have d := (tendsto_pow_atTop (by decide : 3*0+2 ≠ 0)).comp (first_top hL hg hl v u)
  have a := first_bound S r hL (v:=v) hg hl small hm u 0
  let z := running (L:=L) (separationIndex v l u) g
  have q (c : ℝ) : Tendsto (fun w => c / (firstF L g v l u w)^(3*0+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop d
  have y (c : ℝ) : Tendsto (fun w => c * (z^3 / (firstF L g v l u w)^(3*0+2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (q (z^3)).const_mul c
  refine ⟨?_,?_,?_⟩ <;> rw [tendsto_zero_iff_norm_tendsto_zero]
  · exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (a.mono fun w b => (b (o w)).1)
      (y (r.back m))
  · exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (a.mono fun w b => (b (o w)).2.1) (y (2*r.D))
  · exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (a.mono fun w b => (b (o w)).2.2)
      (q (firstCost r S.rate₀ m z 0))

theorem first_product (hg : 0 < g) (hl : 2 ≤ l.val) (small : L*g/4 ≤ 1)
    (hm : 0 ≤ m) :
    Tendsto (fun w => (o w).product.im / distance L (fraction (separationIndex v l u))) atTop
      (𝓝 (continuumOdd hL (separationIndex v l u) hg)) := by
  let a := separationIndex v l u
  let d := distance L (fraction a)
  have h := (geom a hL).distance_pos
  have t := ((scaled_limit a hg hL).comp ((fine_mesh hl).comp (tendsto_add_atTop_nat 1))).const_mul d
  have e := (first_vanish o hg hl small hm).2.2
  have i := (Complex.continuous_im.tendsto _).comp e
  have b := (t.sub i).div_const d
  simpa only [Function.comp_def,Complex.sub_im,Complex.zero_im,initial_value _ _ hL hg,
    a,d,sub_sub_cancel,sub_zero,mul_div_cancel_left₀ _ h.ne',continuumOdd] using b

#print axioms first_vanish
#print axioms first_product
end YMCS.Torus.ParityClover.Grid
end
