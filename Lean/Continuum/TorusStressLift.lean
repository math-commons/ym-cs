import TorusStressFill
/-! The three corner tests give a simultaneous short-time bound on the full spatial square. -/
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

lemma shorten_nn (S : Spectrum D) (a : 0 < t) (b : 0 < x) (c : 0 < y)
    (e : t ≤ T) (r : 0 ≤ E D z T x y) : 0 ≤ E D z t x y := by
  have q := a.trans_le e
  have m := slope_lower (z:=z) S q b c
  have w := excess_change (z:=z) S a b c e
  apply nonneg_of_mul_nonneg_left _ q
  nlinarith only [mul_nonneg a.le r,mul_le_mul_of_nonneg_left m (sub_nonneg.mpr e),
    mul_le_mul_of_nonneg_left w q.le]

lemma Corners.positive (h : Corners S B T C z) (a : 0 < t) (u : t ≤ T)
    (b : x ∈ Set.Icc B T) (c : y ∈ Set.Icc B T) : 0 ≤ E D z t x y := by
  have i := h.pos.trans_le b.1
  have j := h.pos.trans_le c.1
  have p := h.far_pos
  have r := shorten_nn S j p p c.2 h.zero.ge
  rw [excess_turn S.tr j p p] at r
  have f := shorten_nn S i j p b.2 r
  rw [excess_turn S.tr i j p] at f
  exact shorten_nn S a i j u f

lemma Corners.screen (h : Corners S B T C z) : Leveled S B T (6*C) z := by
  have p := h.pos
  refine ⟨⟨p,by linarith [h.order],by linarith [h.cost],?_⟩,h.zero⟩
  intro x a y b
  have v := h.fill a b
  have n := h.positive (by positivity) h.order a b
  refine (effective_ge (S.heat _ _ (p.trans_le a.1) (p.trans_le b.1)) p).trans ?_
  rw [effective,exp_le_exp]
  unfold LimitRank.excess at v n
  linarith only [v,n]

end YMCS.Marked.Stress
end
