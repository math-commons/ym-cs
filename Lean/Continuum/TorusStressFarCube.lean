import TorusStressScreen
/-! Fix the pressure by setting the log residual of the far cube to zero. Three successive shortenings bound the entire box. -/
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

structure Leveled (S : Spectrum D) (B T C z : ℝ) : Prop extends Screen S B T C where
  zero : LimitRank.excess D z T T T = 0

lemma Screen.level (h : Screen S B T C) : ∃ z, Leveled S B T C z := by
  have p := h.positive h.endpt
  exact ⟨D T T T / (T*T*T),h,by rw [LimitRank.excess,div_mul_cancel₀ _ (by positivity),sub_self]⟩

lemma Leveled.bound_box (h : Leveled S B T C z) (a : t ∈ Set.Icc B T)
    (b : x ∈ Set.Icc B T) (c : y ∈ Set.Icc B T) :
    0 ≤ LimitRank.excess D z t x y ∧ LimitRank.excess D z t x y ≤ 3*C := by
  have e := h.endpt
  have p := h.positive e
  have i := h.contract c e e h.zero.ge h.zero.le
  rw [excess_turn S.tr (h.positive c) p p] at i
  have j := h.contract b c e i.1 i.2
  rw [excess_turn S.tr (h.positive b) (h.positive c) p] at j
  have v := h.contract a b c j.1 j.2
  exact ⟨v.1,by linarith only [v.2]⟩

lemma Leveled.rate (h : Leveled S B T C z) (b : x ∈ Set.Icc B T)
    (c : y ∈ Set.Icc B T) :
    slopeAt S z x y ≤ 3*C/T := by
  rw [le_div_iff₀ (h.positive h.endpt),mul_comm]
  exact (slope_lower S (h.positive h.endpt) (h.positive b) (h.positive c)).trans
    (h.bound_box h.endpt b c).2

end YMCS.Marked.Stress
end
