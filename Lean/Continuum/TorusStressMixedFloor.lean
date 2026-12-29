import TorusStressExact
/-! A sufficient one-sided order-five bound on the mixed covariance. No bound on the pure energy row enters. -/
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

variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}

def MixedFloor (k : ℤ) (L : Period) (a : ℝ) : Prop :=
  ∃ d K : ℝ, 0 < d ∧ 0 ≤ K ∧ ∀ᶠ q in approach (thermalNode (R:=1)) L,
    ∀ s ∈ Set.Ioo (1-d) (1+d), -K*q.a^5 ≤ a*mixedDiff q k s

lemma MixedFloor.lower (w : MixedFloor k L a) :
    Lower (approach thermalNode L) (weight a (fun q => feedback q k)) := by
  obtain ⟨d,K,m,n,c⟩ := w
  refine ⟨d,16*K,m,by positivity,?_⟩
  filter_upwards [c] with q b s u
  rw [weight,feedback,← mul_div_assoc,le_div_iff₀ (pow_pos q.pos 5)]
  linear_combination 16 * b s u

theorem MixedFloor.test (w : MixedFloor k L a) (m : a ≠ 0)
    (v : ∃ z, contactMean k L z) : ContactTest k L :=
  ⟨v,a,m,w.lower.control ((show Primitive (fun q => mark q k) (fun q => feedback q k)
    from fun q _ => mark_deriv q k).weighted a)⟩

end YMCS.Marked.Stress
end
