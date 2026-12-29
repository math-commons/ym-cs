import TorusStressFullRange
/-! Pressure is fixed at the far cube. A bound on three short-time traces controls all eight corners by cyclic symmetry. -/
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

open Real Five.Exterior Five.Exterior.LimitRank Shell.LocalPhase
variable {S : Spectrum D} {r d : ℕ} {C B T R H δ ε K s : ℝ}
local notation "E" => LimitRank.excess

structure Corners (S : Spectrum D) (B T C z : ℝ) : Prop where
  pos : 0 < B
  order : 2*B ≤ T
  cost : 0 ≤ C
  zero : E D z T T T = 0
  bound : ∀ x y, (x=B ∧ y=B) ∨ (x=B ∧ y=T) ∨ (x=T ∧ y=T) →
    heatMass (fun t => D t x y) (S.L x y) B ≤ exp C

lemma Corners.far_pos (h : Corners S B T C z) : 0 < T := by linarith [h.pos,h.order]

lemma Corners.shorten (h : Corners S B T C z) (a : 0 < x) (b : 0 < y)
    (v : (x=B ∧ y=B) ∨ (x=B ∧ y=T) ∨ (x=T ∧ y=T))
    (p : 0 ≤ H) (e : E D z T x y ≤ H) : E D z B x y ≤ H+C := by
  have m := S.heat x y a b
  have w := log_le_log (mass_pos m h.pos) (h.bound x y v)
  rw [log_mass m,log_exp] at w
  have u : B*slopeAt S z x y ≤ H := by
    rcases le_total 0 (slopeAt S z x y) with i|i
    · exact (mul_le_mul_of_nonneg_right (by linarith [h.order,h.pos] : B ≤ T) i).trans
        ((slope_lower S h.far_pos a b).trans e)
    exact (mul_nonpos_of_nonneg_of_nonpos h.pos.le i).trans p
  unfold slopeAt at u
  unfold LimitRank.excess
  linarith only [w,u]

lemma Corners.end_bounds (h : Corners S B T C z) :
    E D z B B B ≤ 3*C ∧ E D z B B T ≤ 3*C ∧ E D z B T T ≤ 3*C := by
  have a := h.shorten h.far_pos h.far_pos (Or.inr (Or.inr ⟨rfl,rfl⟩)) (le_refl (0:ℝ)) h.zero.le
  have b := h.shorten h.pos h.far_pos (Or.inr (Or.inl ⟨rfl,rfl⟩)) h.cost
    (by rw [excess_turn S.tr h.far_pos h.pos h.far_pos,excess_turn S.tr h.far_pos h.far_pos h.pos]
        linarith)
  have c := h.shorten h.pos h.pos (Or.inl ⟨rfl,rfl⟩) (add_nonneg h.cost h.cost)
    (by rw [excess_turn S.tr h.far_pos h.pos h.pos,excess_turn S.tr h.pos h.far_pos h.pos]
        exact b)
  exact ⟨by linarith,by linarith [h.cost],by linarith [h.cost]⟩

end YMCS.Marked.Stress
end
