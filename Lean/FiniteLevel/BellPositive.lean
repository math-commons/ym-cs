import BellDrop
/-!
# A strict positive lower bound on the mean energy in thermal units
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

theorem force_drop (u : ready N β) (p : Prices 1 D) (k : ℤ) (v : 2 ≤ V N) :
    Stencil.slope N k β * β * jumpFactor k D ≤ -V N := by
  have d := drop u p k v
  have b : 0 < β := by linarith only [u.2.1]
  have j := jump_large p k
  have t := excess_nn u.1 k b.le (mul_pos b (one_pos.trans j)).le
  unfold excess at t
  have l : Stencil.slope N k β * (β*jumpFactor k D-β) < 0 := by linarith only [d,t,v]
  have g := neg_of_mul_neg_left l (sub_nonneg.mpr (le_mul_of_one_le_right b.le j.le))
  linarith only [t,d,mul_neg_of_neg_of_pos g b]

theorem mean_floor (u : ready N β) (p : Prices 1 D) (k : ℤ) (v : 2 ≤ V N) :
    1 / jumpFactor k D ≤ β / V N * energySum k N β := by
  have z := force_drop u p k v
  rw [negative] at z
  have j := one_pos.trans (jump_large p k)
  have g := Vpos N
  field_simp
  linarith only [z]

theorem mean_bounds (q : Family lmt W b L) (p : Prices 1 D) (k : ℤ) :
    ∀ᶠ i in lmt, b i / V (W i) * energySum k (W i) (b i) ∈
      Set.Icc (1 / jumpFactor k D) (price k D) := by
  filter_upwards [q.prepaid,q.large.eventually (eventually_ge_atTop 2)] with i r v
  refine ⟨mean_floor r p k v,?_⟩
  have t := slope_bound r.1 p r.2.1 (Mirror.fund p k r.2.2)
  rw [negative,abs_neg] at t
  have z : energySum k (W i) (b i) ≤ V (W i) * (price k D / b i) := (le_abs_self _).trans t
  have b' : 0 < b i := by linarith only [r.2.1]
  have g := Vpos (W i)
  field_simp at z ⊢
  linarith only [z]

def spanFactor (k : ℤ) (D : ℝ) := 2 + 2 * jumpFactor k D * price k D

lemma span_large (p : Prices 1 D) (k : ℤ) : 1 < spanFactor k D := by
  have s := one_pos.trans (jump_large p k)
  unfold spanFactor
  linarith only [mul_pos s (price_pos k D)]

theorem force_rise (u : ready N β) (p : Prices 1 D) (k : ℤ) (v : 2 ≤ V N)
    (h : ready N (β*spanFactor k D)) :
    V N ≤ (Stencil.slope N k (β*spanFactor k D) - Stencil.slope N k β) *
      β * (2 * jumpFactor k D) := by
  have a := force_drop u p k v
  have b : 0 < β := by linarith only [u.2.1]
  have s := one_pos.trans (span_large p k)
  have t : -Stencil.slope N k (β*spanFactor k D) ≤ V N * (price k D / (β*spanFactor k D)) :=
    (neg_le_abs _).trans (slope_bound h.1 p h.2.1 (Mirror.fund p k h.2.2))
  have j := one_pos.trans (jump_large p k)
  have g := Vpos N
  have z : -Stencil.slope N k (β*spanFactor k D) ≤ V N / (β*(2*jumpFactor k D)) := by
    refine t.trans ?_
    field_simp
    unfold spanFactor
    linarith
  rw [le_div_iff₀ (by positivity)] at z
  linarith only [a,z]

#print axioms force_drop
#print axioms mean_floor
#print axioms mean_bounds
#print axioms span_large
#print axioms force_rise
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
