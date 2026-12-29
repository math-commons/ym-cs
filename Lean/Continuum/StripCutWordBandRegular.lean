import StripCutWordBandNeeded
/-! Under a separate microscopic regularity estimate for each probe, excitation is equivalent to a one-step slope lower bound. -/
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

def MicroRegular (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) :=
  ∀ i, ∃ C : ℝ, ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    let s := ticksAt α R 1 (ψ t)
    localSquare s (short (Torus.beta g (α (ψ t))) k (U i (φ a) (ψ t))
      (ticksAt α R (L (φ a)-2*H i-4) (ψ t)-1) s) ≤ C

theorem Survey.regular (v : Survey g k U H₀ ψ φ A Nat.succ)
    (w : Scales α R g L ψ φ)
    (u : MicroRegular g k U H₀ ψ φ)
    (h : ∀ s, T s (origin A 0) = origin A 0)
    (b : Excited A) : ∃ i δ C, 0 < δ ∧ MicroBounds g k U H₀ ψ φ i δ C := by
  obtain ⟨j,y⟩ := A.spectral.detect one_pos (excited_iff.mp b)
  have f : 0 < step A.data j 0 := by
    norm_num [Mixed.step] at y ⊢
    exact y
  cases j with
  | zero => exact (f.ne (fixed_drop h 0).symm).elim
  | succ i =>
    have l := (v.read i 3 0 rfl (by norm_num : (1:ℝ)+(0:ℕ)=1)).sub
      (v.read i 2 1 rfl (by norm_num : (1:ℝ)+(1:ℕ)=2))
    norm_num [Mixed.step] at f
    obtain ⟨δ,e,t⟩ := l.positive.mp (sub_pos.mpr f)
    obtain ⟨C,r⟩ := u i
    refine ⟨i,δ,C,e,?_⟩
    filter_upwards [t,r] with a d m
    filter_upwards [d,m] with j z n
    exact ⟨z.trans (necessary (w.beta j) k _ _ (positive_ticks _ _ _ _)),n⟩

theorem b_one_iff (d : Original g k U H₀ ψ φ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (l : Tendsto L atTop atTop)
    (w : ∀ i, Width α R (D i) (H₀ i)) (u : MicroRegular g k U H₀ ψ φ) :
    Excited A ↔ ∃ i δ C, 0 < δ ∧ MicroBounds g k U H₀ ψ φ i δ C := by
  obtain ⟨_,h⟩ := d.unified
  refine ⟨(survey d p z q a l w).regular ⟨p,z,a,q,l,h.mesh,h.volume⟩ u d.invariant.2,?_⟩
  rintro ⟨_,_,_,e,b⟩
  exact b_one d p z q a l w e b

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
