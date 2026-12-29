import TorusStressInner
/-! A single small decrease between nested cubes controls the oscillation of the excess on every intervening rectangle. -/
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

lemma Inner.compare (h : Inner S B T C z R δ) (a : t ∈ Set.Icc B R)
    (b : x ∈ Set.Icc B R) (c : y ∈ Set.Icc B R)
    (i : t ≤ s) (j : x ≤ u) (k : y ≤ v) (l : s ≤ R) (m : u ≤ R) (n : v ≤ R) :
    LimitRank.excess D z s u v - LimitRank.excess D z t x y ≤ 3*δ := by
  have g (w : ℝ) (e : w ∈ Set.Icc B R) := h.positive (h.inc e)
  have d : s ∈ Set.Icc B R := ⟨a.1.trans i,l⟩
  have e : u ∈ Set.Icc B R := ⟨b.1.trans j,m⟩
  have f : v ∈ Set.Icc B R := ⟨c.1.trans k,n⟩
  have A := h.line a b c i l
  have B := h.line c d b k n
  have E := h.line b f d j m
  rw [excess_turn S.tr (g _ d) (g _ b) (g _ c)] at A
  rw [excess_turn S.tr (g _ f) (g _ d) (g _ b)] at B
  rw [excess_turn S.tr (g _ e) (g _ f) (g _ d)] at E
  linarith only [A,B,E]

lemma Inner.local_box (h : Inner S B T C z R δ)
    (e : B ≤ s) (q : 3*s ≤ R)
    (w : LimitRank.excess D z s s s - LimitRank.excess D z (3*s) (3*s) (3*s) ≤ δ)
    (a : t ∈ Set.Icc s (3*s)) (b : x ∈ Set.Icc s (3*s)) (c : y ∈ Set.Icc s (3*s)) :
    LimitRank.excess D z s s s - 4*δ ≤ LimitRank.excess D z t x y ∧
      LimitRank.excess D z t x y ≤ LimitRank.excess D z s s s + 3*δ := by
  have j : Set.Icc s (3*s) ⊆ Set.Icc B R := Set.Icc_subset_Icc e q
  have p : s ∈ Set.Icc B R := ⟨e,a.1.trans (a.2.trans q)⟩
  have g := h.compare p p p a.1 b.1 c.1 (j a).2 (j b).2 (j c).2
  have f := h.compare (j a) (j b) (j c) a.2 b.2 c.2 q q q
  constructor <;> linarith only [g,f,w]

end YMCS.Marked.Stress
end
