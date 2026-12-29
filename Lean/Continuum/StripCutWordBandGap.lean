import StripCutWordBandDecay
/-! For the actual Hilbert space, vanishing of all fixed compact low-energy bands is necessary and sufficient for the operator estimate. -/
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

open scoped InnerProductSpace
variable {m₀ : ℝ}

lemma fixed_drop (a : ∀ s, T s (origin A i) = origin A i) (n : ℕ) :
    step A.data i n = 0 := by
  have v (t : ℝ) (p : 0 < t) : A.data t i i = ⟪origin A i,origin A i⟫_ℂ := by
    have h := realize A i i ⟨t,p.le⟩ p
    rw [a] at h
    exact h.symm
  rw [Mixed.step,v _ (by positivity),v _ (by positivity),sub_self]

theorem Late.gap (y : Late g k U H₀ ψ φ A Nat.succ) (w : Scales α R g L ψ φ)
    (a : ∀ s, T s (origin A 0) = origin A 0) (b : 0 < m₀) :
    Gap A m₀ ↔ Exclusion g k U H₀ ψ φ (exp (-m₀)) := by
  refine ⟨y.exclude w,fun v => gap_iff.mpr ((A.spectral.sparse_iff b).mpr ?_)⟩
  rintro (_|i) n
  · exact ⟨n,le_rfl,by rw [fixed_drop a,fixed_drop a,mul_zero]⟩
  exact ⟨n+1,Nat.le_succ n,y.ratio_of_small w (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr b.le)) v i n⟩

theorem gap_original (v : Original g k U H₀ ψ φ A) (p : ∀ i, 0 < α i)
    (z : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g) (a : 0 < R) (l : Tendsto L atTop atTop)
    (w : ∀ j, Width α R (D j) (H₀ j)) (b : 0 < m₀) :
    Gap A m₀ ↔ Exclusion g k U H₀ ψ φ (exp (-m₀)) := by
  obtain ⟨C,u⟩ := v.unified
  exact (late_original v p z q a l w).gap ⟨p,z,a,q,l,u.mesh,u.volume⟩ v.invariant.2 b

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
