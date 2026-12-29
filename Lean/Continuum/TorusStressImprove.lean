import TorusStressLift
/-! Keep the sharper count at the smallest corner while using the coarser interior bound only for variation. -/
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

lemma Corners.small (h : Corners S B T C z) (u : B ≤ R)
    (i : Inner S B T (6*C) z R δ) : E D z B B B ≤ C + δ := by
  have p := S.heat _ _ h.pos h.pos
  have v := log_le_log (mass_pos p h.pos) (h.bound B B (Or.inl ⟨rfl,rfl⟩))
  rw [log_mass p] at v
  rw [log_exp] at v
  have c : B ∈ Set.Icc B T := ⟨le_refl _,i.order⟩
  have a := mul_le_mul_of_nonneg_left (i.rate c c) h.pos.le
  have b := mul_le_mul_of_nonneg_right u
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) i.cost) h.far_pos.le)
  have w := a.trans (b.trans i.slack)
  unfold slopeAt at w
  unfold LimitRank.excess
  linarith only [w,v]

lemma corner_bounds {S : Spectrum (rect P)} (h : Corners S B T C z)
    (i : Inner S B T (6*C) z R δ) (e : B ≤ s) (q : 3*s ≤ R)
    (w : E (rect P) z s s s - E (rect P) z (3*s) (3*s) (3*s) ≤ δ) :
    |Five.delta (Five.box P s)| ≤ 7*δ ∧ Five.logB (Five.box P s) ≤ C + 6*δ := by
  have p := h.pos.trans_le e
  have a : s ∈ Set.Icc s (3*s) := ⟨le_rfl,by linarith⟩
  have c : 3*s ∈ Set.Icc s (3*s) := ⟨by linarith,le_rfl⟩
  have m := a.2.trans q
  have t : B ∈ Set.Icc B R := ⟨le_rfl,e.trans m⟩
  have r := i.compare t t t e e e m m m
  have j := (i.local_box e q w a a c).1
  have l := h.small t.2 i
  refine ⟨(five_bounds i e q w).1,?_⟩
  simp only [LimitRank.excess,rect] at j l r
  simp only [Five.logB,Five.box,one_mul]
  linarith only [j,l,r]

end YMCS.Marked.Stress
end
