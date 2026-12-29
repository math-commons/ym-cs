import TorusStressVariation
/-! On a flat range of scales both the Jensen deficit and the rank diagnostic have quantitative bounds. -/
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

lemma five_bounds {S : Spectrum (rect P)} (h : Inner S B T C z R δ)
    (e : B ≤ s) (q : 3*s ≤ R)
    (w : LimitRank.excess (rect P) z s s s -
      LimitRank.excess (rect P) z (3*s) (3*s) (3*s) ≤ δ) :
    |Five.delta (Five.box P s)| ≤ 7*δ ∧ Five.logB (Five.box P s) ≤ C + 3*δ := by
  have p := h.pos.trans_le e
  have a : s ∈ Set.Icc s (3*s) := ⟨le_rfl,by linarith⟩
  have b : 2*s ∈ Set.Icc s (3*s) := ⟨by linarith,by linarith⟩
  have c : 3*s ∈ Set.Icc s (3*s) := ⟨by linarith,le_rfl⟩
  have k : s ∈ Set.Icc B R := ⟨e,a.2.trans q⟩
  have l := h.high k k k
  have i := h.local_box e q w a a a
  have j := h.local_box e q w a a c
  have g := h.local_box e q w a c c
  have m := h.local_box e q w c c c
  have n := h.local_box e q w b b b
  simp only [LimitRank.excess,rect] at i j g m n l
  simp only [Five.delta,Five.logB,Five.box,one_mul]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [i.1,j.1,g.1,m.1,n.2]
  · linarith only [i.2,j.2,g.2,m.2,n.1]
  linarith only [j.1,l]

end YMCS.Marked.Stress
end
