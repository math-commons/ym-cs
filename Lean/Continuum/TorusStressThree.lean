import TorusStressDouble
/-! The test uses three spatial pairs at a single scale, with a common doubling in the time direction. -/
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

def threePairs (B T x y : ℝ) :=
  (x=B ∧ y=B) ∨ (x=B ∧ y=T) ∨ (x=T ∧ y=T)

lemma three_mem (a : B ≤ T) (q : threePairs B T x y) : x ∈ Set.Icc B T ∧ y ∈ Set.Icc B T := by
  have i : B ∈ Set.Icc B T := ⟨le_rfl,a⟩
  have j : T ∈ Set.Icc B T := ⟨a,le_rfl⟩
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨i,i⟩
  · exact ⟨i,j⟩
  exact ⟨j,j⟩

def TripleTime (k : ℤ) (r : ℕ) (K : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ x y, threePairs B (K*B) x y →
    ∃ᶠ q in cutFilter x y B, ratioAt k q ≤ (r:ℝ)+1/8

lemma triple_corner (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (v : 0 < r) (a : 2 ≤ K) (w : TripleTime k r K) :
    ∃ B z : ℝ, Corners S B (K*B) (rankCost r) z := by
  obtain ⟨B,p,h⟩ := w
  have i := mul_le_mul_of_nonneg_right a p.le
  have j : 0 < K*B := by linarith
  refine ⟨B,rect P (K*B) (K*B) (K*B) / ((K*B)*(K*B)*(K*B)),p,i,rankCost_nonneg v,?_,?_⟩
  · rw [LimitRank.excess,div_mul_cancel₀ _ (by positivity),sub_self]
  intro x y b
  obtain ⟨m,n⟩ := three_mem (by linarith : B ≤ K*B) b
  have u := p.trans_le m.1
  have t := p.trans_le n.1
  rw [rankCost_exp]
  exact (effective_ge (S.heat _ _ u t) p).trans
    (le_of_tendsto_of_frequently (doubled_limit f p u t) (h x y b))

end YMCS.Marked.Stress
end
