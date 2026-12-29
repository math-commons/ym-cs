import TorusStressCorners
/-! Separate convexity fills the transverse square from the corners. Fractional monotonicity gives a lower bound with no trace cap. -/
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

lemma Corners.interpolate (h : Corners S B T C z) (a : t ∈ Set.Icc B T)
    (b : 0 < x) (c : 0 < y) (e : E D z B x y ≤ H) (f : E D z T x y ≤ H) :
    E D z t x y ≤ H := by
  have p : 0 < T-B := by linarith [h.pos,h.order]
  let i := (T-t)/(T-B)
  let j := (t-B)/(T-B)
  have g : 0 ≤ i := div_nonneg (sub_nonneg.mpr a.2) p.le
  have m : 0 ≤ j := div_nonneg (sub_nonneg.mpr a.1) p.le
  have q : i+j=1 := by unfold i j; field_simp; ring
  have u : i*B+j*T=t := by unfold i j; field_simp; ring
  have v := (S.tr.convex b c).2 (show B ∈ Set.Ioi 0 from h.pos)
    (show T ∈ Set.Ioi 0 from h.far_pos) g m q
  simp only [smul_eq_mul,u] at v
  unfold LimitRank.excess at e f ⊢
  linear_combination v + i*e + j*f + z*x*y*u + H*q

lemma Corners.fill (h : Corners S B T C z)
    (a : x ∈ Set.Icc B T) (b : y ∈ Set.Icc B T) : E D z B x y ≤ 3*C := by
  have p := h.pos
  have r := h.far_pos
  obtain ⟨u,v,w⟩ := h.end_bounds
  have m : E D z T B B ≤ 3*C := by
    rw [excess_turn S.tr r p p,excess_turn S.tr p r p]
    exact v
  have n : E D z T T B ≤ 3*C := by rwa [excess_turn S.tr r r p]
  have g : E D z B T B ≤ 3*C := by rwa [excess_turn S.tr p r p]
  have i := h.interpolate a p p u m
  have j := h.interpolate a r p g n
  rw [excess_turn S.tr (p.trans_le a.1) p p,excess_turn S.tr p (p.trans_le a.1) p] at i
  rw [excess_turn S.tr (p.trans_le a.1) r p,excess_turn S.tr p (p.trans_le a.1) r] at j
  rw [excess_turn S.tr p (p.trans_le a.1) (p.trans_le b.1)]
  exact h.interpolate b p (p.trans_le a.1) i j

end YMCS.Marked.Stress
end
