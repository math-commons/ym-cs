import TorusStressPlateau
import TorusStressFiveBox
/-! A finite aspect ratio depending only on the tolerance and the logarithmic bound suffices. -/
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

lemma reach_choice (a : 0 < δ) (_p : 0 ≤ C) :
    ∃ (N : ℕ) (K : ℝ), 3*C < N*δ ∧ 1 ≤ K ∧ (3:ℝ)^N ≤ K ∧
      ∀ B : ℝ, 0 < B → (3:ℝ)^N * B * (3*C/(K*B)) ≤ δ := by
  obtain ⟨N,v⟩ := exists_nat_gt (3*C/δ)
  let R := (3:ℝ)^N
  let K := max R (R*(3*C)/δ)
  have m : R ≤ K := le_max_left _ _
  have q : 1 ≤ R := one_le_pow₀ (by norm_num)
  have t : 0 < K := zero_lt_one.trans_le (q.trans m)
  refine ⟨N,K,(div_lt_iff₀ a).mp v,q.trans m,m,fun B h => ?_⟩
  have e := (div_le_iff₀ a).mp (show R*(3*C)/δ ≤ K from le_max_right _ _)
  change R*B*(3*C/(K*B)) ≤ δ
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right e h.le]

lemma screen_to_five {S : Spectrum (rect P)} (a : 0 < δ) (p : 0 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ B : ℝ, Screen S B (K*B) C →
      ∃ s : ℝ, 0 < s ∧ |Five.delta (Five.box P s)| ≤ 7*δ ∧
        Five.logB (Five.box P s) ≤ C + 3*δ := by
  obtain ⟨N,K,i,j,m,w⟩ := reach_choice a p
  refine ⟨K,j,fun B b => ?_⟩
  obtain ⟨z,v⟩ := b.level
  have h : Inner S B (K*B) C z (3^N*B) δ :=
    ⟨v,mul_le_mul_of_nonneg_right m b.pos.le,w B b.pos⟩
  obtain ⟨s,e,g,t⟩ := h.plateau i
  exact ⟨s,b.pos.trans_le e,five_bounds h e g t⟩

end YMCS.Marked.Stress
end
