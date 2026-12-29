import SignedFiveSubrows
/-! Relabel and repeat a transverse direction without increasing the reserved empty seam. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

lemma lift_layer (a : Layer r 1 s P f n t) (q : e ≠ 2)
    (h : ∀ f m s, P f m s → Q (expand r e i f) m s) :
    Layer r 1 s Q (expand r e i f) n t := by
  obtain ⟨x,u,rfl,l⟩ := a
  obtain ⟨y,w,v,c⟩ := l.lift q h
  exact ⟨y,by rw [w,u],v.symm,c⟩

lemma lift_across (a : Across σ r 1 s P f n t) (q : σ e ≠ 2)
    (h : ∀ f m s, P f m s → Q (expand r e i f) m s) :
    Across σ r 1 s Q (expand r e i f) n t := by
  unfold Across at a ⊢
  rw [rename_expand]
  refine lift_layer a q fun g m u z => ?_
  rw [rename_expand,Equiv.symm_apply_apply]
  exact h _ _ _ z

lemma seam_one (i : ℕ) (a : Across first r 1 m (Across (Equiv.refl Axis) r 1 s P) f n t) :
    Across first r 1 m (Across (Equiv.refl Axis) r 1 s (pushed r i 1 P))
      (expand r 1 i f) n t := by
  refine lift_across a (by decide : first 1 ≠ 2) fun g j y v => ?_
  refine lift_across v (by decide : (Equiv.refl Axis) 1 ≠ 2) fun u _ _ w => ?_
  exact ⟨u,w,rfl⟩

lemma seam_zero (i : ℕ) (a : Across (Equiv.refl Axis) r 1 s P f n t) :
    Across (Equiv.refl Axis) r 1 s (pushed r i 0 P) (expand r 0 i f) n t := by
  refine lift_across a (by decide : (Equiv.refl Axis) 0 ≠ 2) fun u _ _ w => ?_
  exact ⟨u,w,rfl⟩

end YMCS.Marked.Shell.LocalPhase
end
