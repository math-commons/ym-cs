import TorusStressMargin
/-! At just one common physical time, bound the ground-normalized total across the indicated spatial interval. Cutoffs may depend on the spatial pair. -/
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

def OneTime (k : ℤ) (r : ℕ) (K : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ x ∈ Set.Icc B (K*B), ∀ y ∈ Set.Icc B (K*B),
    ∃ᶠ q in cutFilter x y B, initialMass k q ≤ (r:ℝ) + 1/8

lemma one_screen (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (v : 0 < r) (a : 1 ≤ K) (w : OneTime k r K) :
    ∃ B : ℝ, Screen S B (K*B) (rankCost r) := by
  obtain ⟨B,p,b⟩ := w
  refine ⟨B,p,le_mul_of_one_le_left p.le a,rankCost_nonneg v,fun x i y j => ?_⟩
  rw [rankCost_exp]
  exact le_of_tendsto_of_frequently
    (initial_limit f S p (p.trans_le i.1) (p.trans_le j.1)) (b x i y j)

theorem rank_width (v : 0 < r) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (k : ℤ) (P : Period → ℝ),
      Candidate 1 k P → OneTime k r K → finiteRank P r := by
  obtain ⟨δ,p,a⟩ := margin r
  obtain ⟨N,K,i,j,m,w⟩ := reach_choice p (rankCost_nonneg v)
  refine ⟨K,j,fun k P c b => ?_⟩
  obtain ⟨u,f⟩ := relative_data c
  obtain ⟨S⟩ := spectra u.trace
  obtain ⟨B,d⟩ := one_screen f S v j b
  obtain ⟨z,t⟩ := d.level
  have h : Inner S B (K*B) (rankCost r) z (3^N*B) δ :=
    ⟨t,mul_le_mul_of_nonneg_right m d.pos.le,w B d.pos⟩
  obtain ⟨s,e,g,y⟩ := h.plateau i
  obtain ⟨l,o⟩ := five_bounds h e g y
  obtain ⟨small,q⟩ := a _ l o
  exact rank_of_fit c v (d.pos.trans_le e) small q

end YMCS.Marked.Stress
end
