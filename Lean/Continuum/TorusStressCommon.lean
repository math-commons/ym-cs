import TorusStressClosure
/-! Subtract a common scalar from the two signed mixed responses. The optimal maximum error is half their difference in absolute value. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Shell.LocalPhase Cyclic
variable {H : Mesh 1 → ℝ}

lemma common_scalar (x y b : ℝ) :
    (∃ c : ℝ, |x-c| ≤ b/2 ∧ |y-c| ≤ b/2) ↔ |x-y| ≤ b := by
  simp only [abs_le]
  constructor
  · rintro ⟨c,⟨a,d⟩,e,f⟩
    constructor <;> linarith
  rintro ⟨a,d⟩
  exact ⟨(x+y)/2,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def sharedBound (k : ℤ) (L : Period) (H : Mesh 1 → ℝ) : Prop :=
  ∃ K : Mesh 1 → ℝ, Tendsto (fun q => K q * H q) (approach thermalNode L) (𝓝 0) ∧
    ∀ᶠ q in approach thermalNode L, 0 ≤ K q ∧ ∀ s ∈ Set.Ioo 1 (1+H q),
      ∃ c : ℝ, |mixed q.sides k (beta 1 q.a*s) - c| ≤ K q*q.a^5/2 ∧
        |mixed (cube q.ref) k (beta 1 q.a*s) - c| ≤ K q*q.a^5/2

theorem shared_iff (k : ℤ) (L : Period) (H : Mesh 1 → ℝ) :
    sharedBound k L H ↔ SmallMixed k L H := by
  simp only [sharedBound,SmallMixed,common_scalar,mixedDiff]

theorem fixed_shared (k : ℤ) (a : 0 < x) (b : 0 < y)
    (m : ∀ L ∈ sizes, sharedBound k L (chosen k))
    (c : ∀ L ∈ sizes, ∃ z, Tendsto (fun q => averageAt (contact q k) (endpoint k q))
      (approach thermalNode L) (𝓝 z))
    (h : SeparatedProducts k) : FixedTorusLimit x k y :=
  fixed_short k a b (fun L e => (shared_iff _ _ _).mp (m L e)) c h

end YMCS.Marked.Stress
end
