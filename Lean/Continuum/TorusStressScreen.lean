import TorusStressConverse
/-! A pressure-independent bound at the shortest time, simultaneous across one finite spatial interval. -/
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

structure Screen (S : Spectrum D) (B T C : ℝ) : Prop where
  pos : 0 < B
  order : B ≤ T
  cost : 0 ≤ C
  bound : ∀ x ∈ Set.Icc B T, ∀ y ∈ Set.Icc B T,
    heatMass (fun t => D t x y) (S.L x y) B ≤ exp C

lemma Screen.positive (h : Screen S B T C) (a : t ∈ Set.Icc B T) : 0 < t := h.pos.trans_le a.1

lemma Screen.endpt (h : Screen S B T C) : T ∈ Set.Icc B T := ⟨h.order,le_rfl⟩

lemma Screen.upper (h : Screen S B T C) (a : t ∈ Set.Icc B T)
    (b : x ∈ Set.Icc B T) (c : y ∈ Set.Icc B T) (z : ℝ) :
    LimitRank.excess D z t x y ≤ t*slopeAt S z x y + C := by
  have q := S.heat _ _ (h.positive b) (h.positive c)
  have v := log_le_log (mass_pos q (h.positive a))
    ((mass_decrease q h.pos a.1).trans (h.bound x b y c))
  rw [log_mass q,log_exp] at v
  unfold LimitRank.excess slopeAt
  linarith only [v]

lemma Screen.contract (h : Screen S B T C) (a : t ∈ Set.Icc B T)
    (b : x ∈ Set.Icc B T) (c : y ∈ Set.Icc B T)
    (u : 0 ≤ LimitRank.excess D z T x y) (v : LimitRank.excess D z T x y ≤ H) :
    0 ≤ LimitRank.excess D z t x y ∧ LimitRank.excess D z t x y ≤ H+C := by
  have p := h.positive a
  have q := h.positive h.endpt
  have r := slope_lower (z:=z) S q (h.positive b) (h.positive c)
  have w := excess_change (z:=z) S p (h.positive b) (h.positive c) a.2
  constructor
  · apply nonneg_of_mul_nonneg_left _ q
    nlinarith only [mul_nonneg p.le u,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr a.2),
      mul_le_mul_of_nonneg_left w q.le,q]
  refine (h.upper a b c z).trans (add_le_add_left ?_ C)
  rcases le_total 0 (slopeAt S z x y) with d|d
  · exact (mul_le_mul_of_nonneg_right a.2 d).trans (r.trans v)
  exact (mul_nonpos_of_nonneg_of_nonpos p.le d).trans (u.trans v)

end YMCS.Marked.Stress
end
