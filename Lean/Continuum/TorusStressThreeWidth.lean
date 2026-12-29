import TorusStressThree
/-! A finite aspect ratio depending only on the proposed rank suffices for the three-pair diagnostic. -/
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

theorem triple_width (v : 0 < r) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (k : ℤ) (P : Period → ℝ),
      Candidate 1 k P → TripleTime k r K → finiteRank P r := by
  obtain ⟨δ,p,a⟩ := margin r
  have y := rankCost_nonneg v
  have e : 0 ≤ 6*rankCost r := by positivity
  obtain ⟨N,K,i,_,m,w⟩ := reach_choice (half_pos p) e
  have g : 1 ≤ N := by
    by_contra! d
    rw [show N = 0 by omega,Nat.cast_zero] at i
    linarith
  have q : (2:ℝ) ≤ K :=
    le_trans (by norm_num : (2:ℝ) ≤ 3^1) ((pow_le_pow_right₀ (by norm_num) g).trans m)
  refine ⟨K,q,fun k P c b => ?_⟩
  obtain ⟨u,f⟩ := relative_data c
  obtain ⟨S⟩ := spectra u.trace
  obtain ⟨B,z,d⟩ := triple_corner f S v q b
  have h : Inner S B (K*B) (6*rankCost r) z (3^N*B) (δ/2) :=
    ⟨d.screen,mul_le_mul_of_nonneg_right m d.pos.le,w B d.pos⟩
  obtain ⟨s,l,t,j⟩ := h.plateau i
  obtain ⟨l₁,l₂⟩ := corner_bounds d h l t j
  obtain ⟨small,o⟩ := a (Five.box (relative P 1) s) (by linarith only [l₁,p]) (by linarith only [l₂])
  exact rank_of_fit c v (d.pos.trans_le l) small o

end YMCS.Marked.Stress
end
