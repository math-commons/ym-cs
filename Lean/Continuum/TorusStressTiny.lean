import TorusStressDetectedRegion
/-! An excitation within a split low band becomes small. A uniform lower bound rules out every such splitting. -/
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

open Five.Exterior Real
variable {X Y Z : ℕ → ℝ} {h : ℝ → ℝ} {V : Region} {w : ℝ × ℝ}
variable {S : Spectrum (rect P)} {d : ℕ}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {r : ℕ} {A : ℝ}
variable {μ ν ε B K : ℝ}

lemma inside_small (h : Split X d t b ε μ) (p : 0 < d) (q : 1 ≤ t) (a : 0 < ν)
    (e : 108*ε < (ν/2)^2) (j : ℕ) (g : j < d) : jump X j < ν := by
  have r (i : ℕ) (m : i < d) : |t*(ShortTrace.energy X i + b)| < ν/2 :=
    abs_lt_of_sq_lt_sq ((h.1 i m).2.trans_lt e) (by positivity)
  have y : t*jump X j < ν := by
    unfold jump
    linarith only [(abs_lt.mp (r j g)).2,(abs_lt.mp (r 0 p)).1]
  by_contra! w
  exact y.not_ge (le_mul_of_one_le_left a.le q |>.trans
    (mul_le_mul_of_nonneg_left w (by linarith)))

lemma locked (c : HeatList f X) (h : Split X d t b ε μ) (p : 0 < d)
    (q : 1 ≤ t) (a : 0 < ν) (e : 108*ε < (ν/2)^2)
    (l : Beyond X ν) : d ≤ multiplicity X := by
  by_contra! m
  have v : Excited X (multiplicity X) := ⟨(h.1 _ m).1,(counted c).2.1⟩
  exact (inside_small h p q a e _ m).not_ge (l _ v)

lemma beyond_of_locked (c : HeatList f X) (h : Split X d t b ε μ)
    (l : d ≤ multiplicity X) : Beyond X (μ/2) :=
  fun i e => h.2 i (l.trans ((counted c).minimal e)) e.1

end YMCS.Marked.Stress
end
