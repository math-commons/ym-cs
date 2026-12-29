import FlowIntegral
/-!
# The endpoint correction tends to zero at finite rank and is small from above recurrently otherwise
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

def atScale (P : Period → ℝ) (n m : ℕ) := exp (-target P n m)

lemma jump_limit (p : Candidate 1 l P) (n m : ℕ) :
    Tendsto (jump l n m) atTop (𝓝 (atScale P n (stretch m) - atScale P n m)) :=
  (endpoint_limit p n (stretch m)).neg.rexp.sub
    (((endpoint_limit p n m).comp (tendsto_add_atTop_nat 1)).neg.rexp)

theorem vanishing (a : 0 < n) (u : ThermalBound.Scalar l r) (e : 0 < δ) :
    ∀ᶠ m in atTop, ∀ᶠ j in atTop, -δ < jump l n m j := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨_,d,o,_,w⟩ := (AlongTime.Window.standard_iff p).mpr u
  have x := (Thin.reading_limit w o (aspect_pos n) (thin a)).comp (scale_large n)
  have b : Tendsto (atScale P n) atTop (𝓝 (exp (-log d))) :=
    (x.log (Nat.cast_ne_zero.mpr o.ne')).neg.rexp
  have v : Tendsto stretch atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ stretch i; unfold stretch; omega) tendsto_id
  have g := (b.comp v).sub b
  rw [sub_self] at g
  filter_upwards [g.eventually (lt_mem_nhds (neg_neg_of_pos e))] with m t
  exact (jump_limit p n m).eventually (lt_mem_nhds t)

theorem recurrent (o : 0 < r) (w : ThinDisk.index r ≤ n) (u : ¬ ThermalBound.Scalar l r)
    {d : ℕ → ℝ} (a : Diverges d) :
    ∃ᶠ s in atTop, ∀ᶠ j in atTop, jump l n (timescale s) j < d s := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have g (s : ℕ) : -(testPrice r)⁻¹ ≤ -atScale P n (timescale s) := by
    have z := exceeds o w p u _ (scale_pos (regularGrid (timescale s)) n)
    rw [atScale,target,Real.exp_neg,Real.exp_log ((testPrice_pos _).trans z)]
    exact neg_le_neg (inv_anti₀ (testPrice_pos r) z.le)
  refine (cheap (f:=fun s => -atScale P n (timescale s)) a g).mono fun s e => ?_
  rw [timescale,neg_sub_neg] at e
  exact (jump_limit p n (timescale s)).eventually_lt_const e

#print axioms jump_limit
#print axioms vanishing
#print axioms recurrent

end YMCS.Marked.FiniteLevel.Flow
