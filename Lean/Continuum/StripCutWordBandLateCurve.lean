import StripCutWordBandThree
/-! Sharp factor 16 for the late curvature and a direct lower-bound mechanism using the actual measured correlations. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

def lateCurve (A : Law) (i : ℕ) :=
  (A.data 2 i i).re + (A.data 4 i i).re - 2*(A.data 3 i i).re

lemma sharp_lateCurve (A : Law) (i : ℕ) :
    16*lateCurve A i ≤ ‖center (origin A i)‖^2 := by
  have y := A.spectral.propagate i 0 (1/2)
  refine le_trans ?_ (sharp_step A i)
  norm_num [Mixed.step,lateCurve] at y ⊢
  linarith only [y]

lemma Survey.lateCurve_limit (v : Survey g k U H₀ ψ φ A ι) (i : ℕ) :
    Nested (fun a t => sample g k U H₀ ψ φ i 2 1 a t + sample g k U H₀ ψ φ i 0 3 a t -
      2*sample g k U H₀ ψ φ i 1 2 a t) (lateCurve A (ι i)) := by
  have y := (v.read i 2 1 rfl (by norm_num : (1:ℝ)+(1:ℕ)=2)).sub
    ((v.read i 0 3 rfl (by norm_num : (1:ℝ)+(3:ℕ)=4)).scale (-1))
  have a := y.sub ((v.read i 1 2 rfl (by norm_num : (1:ℝ)+(2:ℕ)=3)).scale 2)
  simp only [neg_one_mul,sub_neg_eq_add] at a
  exact a

lemma Scales.fine (w : Scales α R g L ψ φ) (K : ℝ) :
    ∀ᶠ t in atTop, 2*K ≤ (ticksAt α R 1 (ψ t):ℝ) := by
  have y := (tendsto_nhds_of_tendsto_nhdsWithin w.mesh).div_const R
  have h := reading_limit w.pos w.mesh w.length one_pos
  have e := (y.mul_const (2*K))
  rw [zero_div,zero_mul] at e
  refine w.mono.tendsto_atTop.eventually (show ∀ᶠ t in atTop, 2*K ≤ (ticksAt α R 1 t:ℝ) from ?_)
  filter_upwards [e.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    h.eventually (lt_mem_nhds (show (1:ℝ)/2<1 by norm_num))] with t u j
  exact le_of_mul_le_mul_left (u.trans j).le (div_pos (w.pos _) w.length)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
