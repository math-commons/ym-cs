import StripCutWordBandEventThreshold
/-! Threshold reduction is exact for a bounded affine functional on masks. The signed marginal identifies a maximizing binary mask. -/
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
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}

def Midpoint (F : Mask X → ℝ) :=
  ∀ f b g : Mask X, (∀ x, 2*f.f x = b.f x+g.f x) → 2*F f = F b + F g

variable {L : Mask X → ℝ}

theorem from_binary (a : Midpoint L) (c : ∀ f, |L f| ≤ C)
    (b : ∀ u, Binary u → |L u| ≤ K) (v : Mask X) : |L v| ≤ K := by
  let S := Set.range fun f => |L f|
  have w : BddAbove S := ⟨C,by rintro _ ⟨f,rfl⟩; exact c f⟩
  have u (f : Mask X) : |L f| ≤ sSup S := le_csSup w ⟨f,rfl⟩
  have z : sSup S ≤ (K+sSup S)/2 := by
    refine csSup_le ⟨_,Mask.empty,rfl⟩ ?_
    rintro _ ⟨f,rfl⟩
    obtain ⟨d,g,p,h⟩ := split_mask f
    have q := (abs_add_le (L d) (L g)).trans (add_le_add (b d p) (u g))
    rw [← a f d g h,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at q
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr q
  exact (u v).trans (by linarith only [z])

structure Represents (L : Mask X → ℝ) (ν : SignedMeasure X) : Prop where
  mid : Midpoint L
  cap : ∃ C, ∀ u, |L u| ≤ C
  event : ∀ S h, L (flag S h) = ν S

theorem Represents.upper (e : Represents L ν) (v : Mask X) : |L v| ≤ peak ν := by
  obtain ⟨_,h⟩ := e.cap
  refine from_binary e.mid h ?_ v
  rintro _ ⟨S,u,rfl⟩
  rw [e.event]
  exact abs_bound u

theorem Represents.best (e : Represents L ν) :
    ∃ b, Binary b ∧ ∀ f, |L f| ≤ |L b| := by
  obtain ⟨S,h,u⟩ := optimum ν
  exact ⟨flag S h,⟨S,h,rfl⟩,fun f => by rw [e.event,u]; exact e.upper f⟩

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
