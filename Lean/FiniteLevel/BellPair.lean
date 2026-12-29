import BellDisk
/-!
# Comparison at every coupling increment small relative to the base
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

structure Window (lmt : Filter I) (W : I → Shape) (k : ℤ) (b g : I → ℝ) : Prop where
  step : ∀ᶠ i in lmt, 0 ≤ g i
  scale : Tendsto (fun i => g i / b i) lmt (𝓝 0)
  cost : ∀ x : ℝ, 0 < x → ∀ᶠ i in lmt, chord (W i) k (b i) (x * g i) ≤ x^2 / 4

def change (N : Shape) (k : ℤ) (β h x : ℝ) :=
  value N k (β-x*h) - value N k β

def diff (N M : Shape) (k : ℤ) (β h x : ℝ) :=
  change M k β h x - volumeRate N M * change N k β h x

def tilt (N M : Shape) (k : ℤ) (β h : ℝ) :=
  h * (Stencil.slope M k β - volumeRate N M * Stencil.slope N k β)

lemma shifted (u : Family lmt W b L) (z : Tendsto (fun i => g i / b i) lmt (𝓝 0))
    (x : ℝ) : Family lmt W (fun i => b i - x * g i) L := by
  have y := (z.const_mul x).const_sub 1
  rw [mul_zero,sub_zero] at y
  have j := u.adjust _ y
  have e : ∀ᶠ i in lmt, b i * (1-x*(g i/b i)) = b i-x*g i := by
    filter_upwards [u.good] with i a
    have l := a.2.pos
    field_simp
  refine ⟨j.live,j.escapes.congr' e,j.parity,fun l => (j.spans l).congr' ?_⟩
  filter_upwards [e] with i a
  rw [a]

lemma diff_id (N M : Shape) (k : ℤ) (β h x : ℝ) :
    -(balance N M k (β-x*h)-balance N M k β)/fraction N M = diff N M k β h x := by
  have p := frac_pos N M
  unfold diff change volumeRate balance
  field_simp
  ring

theorem diff_limit (q : Family lmt W b L) (v : Family lmt U b H)
    (z : Tendsto (fun i => g i / b i) lmt (𝓝 0)) (k : ℤ) (x : ℝ) :
    Tendsto (fun i => diff (W i) (U i) k (b i) (g i) x) lmt (𝓝 0) := by
  obtain ⟨P,p,_⟩ := Descent.common_profile k one_pos
  have d := ((shifted q z x).balance_limit (shifted v z x) p).sub (q.balance_limit v p)
  have a := amount_pos q.live
  have c := amount_pos v.live
  have y := d.neg.div (q.portion v) (by positivity)
  rw [sub_self,neg_zero,zero_div] at y
  exact y.congr (fun i => diff_id _ _ _ _ _ _)

lemma tilt_id (N M : Shape) (k : ℤ) (β h x : ℝ) :
    excess M k β (β-x*h) - volumeRate N M * excess N k β (β-x*h) =
      diff N M k β h x + x * tilt N M k β h := by
  unfold diff change tilt excess
  ring

#print axioms shifted
#print axioms diff_id
#print axioms diff_limit
#print axioms tilt_id
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
