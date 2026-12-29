import StripCutWordBandDefect
/-! The band whose weight is tested is fixed before the integer offset is chosen. Only the place of the two word insertions changes. -/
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

def Small (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (l v κ : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    Tiny (Torus.beta g (α (ψ t))) k (U i (φ a) (ψ t))
      (ticksAt α R (L (φ a)-2*H i-4) (ψ t)-1)
      (ticksAt α R 1 (ψ t)-1) (ticksAt α R 1 (ψ t)) l v κ

def Exclusion (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (q : ℝ) :=
  ∀ i l v, q < l → v < 1 → ∀ κ > 0, Small g k U H ψ φ i l v κ

structure Scales (α : ℕ → ℝ) (R g : ℝ) (L : ℕ → ℝ) (ψ φ : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < α i
  mesh : Tendsto α atTop (𝓝[>] 0)
  length : 0 < R
  coupling : 0 < g
  vol : Tendsto L atTop atTop
  mono : StrictMono ψ
  large : StrictMono φ

lemma Scales.beta (w : Scales α R g L ψ φ) (t : ℕ) : 0 ≤ Torus.beta g (α (ψ t)) :=
  (div_pos (by norm_num) (mul_pos (w.pos _) w.coupling)).le

lemma Scales.room (w : Scales α R g L ψ φ) (b : ℝ) (r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    ticksAt α R (L (φ a)-2*b-4) (ψ t) - 1 =
      reserve α R (L (φ a)-2*b-4) r (ψ t) + r*ticksAt α R 1 (ψ t) := by
  filter_upwards [(w.vol.comp w.large.tendsto_atTop).eventually
    (eventually_gt_atTop ((r:ℝ)+2*b+4))] with a h
  rw [Function.comp_apply] at h
  have v : (r:ℝ) < L (φ a)-2*b-4 := by linarith only [h]
  exact (w.mono.tendsto_atTop.eventually (fits w.pos w.mesh w.length v).1).mono
    fun _ t => (Nat.sub_add_cancel t).symm

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
