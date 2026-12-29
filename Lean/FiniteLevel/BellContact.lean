import BellSlide
/-!
# Recovering the center from the maximizing point by differentiation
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
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

def recoverCenter (N : Shape) (k : ℤ) (β D w x : ℝ) :=
  x - Stencil.slope N k (β*x) * β / (2 * V N * tax k D w)

variable (u : Band N β) (p : Prices 1 D) (e : 0 < w)
include u p e

lemma Contact.buffer (v : Contact N k β D w c x) : x ∈ Set.Icc (1+w/4) (2-w/4) := by
  obtain ⟨l,r⟩ := abs_le.mp (v.close u p e)
  constructor <;> linarith [v.center.1,v.center.2]

lemma Contact.stationary (v : Contact N k β D w c x) :
    Stencil.slope N k (β*x) * β = 2 * V N * tax k D w * (x-c) := by
  have b : 0 < β := by linarith only [u.2.1]
  have r := v.buffer u p e
  have j := v.high.isLocalMax (Icc_mem_nhds (by linarith [r.1]) (by linarith [r.2]))
  have f := (Stencil.logarithmic N k (show 0 ≤ β*x by
    exact mul_nonneg b.le (zero_le_one.trans v.index.1))).comp x ((hasDerivAt_id' x).const_mul β)
  have t := (((hasDerivAt_id' x).sub_const c).pow 2).const_mul (V N * tax k D w)
  have m := j.hasDerivAt_eq_zero (f.sub t)
  norm_num at m
  linarith only [m]

theorem Contact.recover (v : Contact N k β D w c x) :
    recoverCenter N k β D w x = c := by
  have a := Vpos N
  have f := tax_pos k D e
  rw [recoverCenter,v.stationary u p e,mul_div_cancel_left₀ _ (by positivity),sub_sub_cancel]

theorem Contact.chord (v : Contact N k β D w c x) (t : |s| ≤ w/4) :
    Bell.chord N k (β*x) (β*s) ≤ 2 * V N * tax k D w * s^2 := by
  obtain ⟨l,r⟩ := abs_le.mp t
  have j := v.buffer u p e
  have g := isMaxOn_iff.mp v.high (x+s) ⟨by linarith [j.1],by linarith [j.2]⟩
  have f := isMaxOn_iff.mp v.high (x-s) ⟨by linarith [j.1],by linarith [j.2]⟩
  unfold penalized at g f
  rw [Bell.chord,← mul_add,← mul_sub]
  linarith only [g,f]

#print axioms Contact.buffer
#print axioms Contact.stationary
#print axioms Contact.recover
#print axioms Contact.chord
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
