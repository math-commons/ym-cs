import TorusStressProductLine
/-! Read each spatial coordinate as the thermal time. A vanishing signal extends first along either line. -/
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

lemma horizontal (d : Five.Trace D) (p : 0 < t) (s : 0 < y) :
    ∃ X, HeatList (fun x => D t x y) X := by
  obtain ⟨X,i⟩ := d.lists s p
  refine ⟨X,i.1,i.2.1,?_⟩
  intro x q
  dsimp only
  rw [d.turn p q s,d.turn s p q]
  exact i.2.2 x q

lemma vertical (d : Five.Trace D) (p : 0 < t) (s : 0 < x) :
    ∃ X, HeatList (fun y => D t x y) X := by
  obtain ⟨X,i⟩ := d.lists p s
  refine ⟨X,i.1,i.2.1,?_⟩
  intro y q
  dsimp only
  rw [d.turn p s q]
  exact i.2.2 y q

def quiet (D : Five.Box) (t x y : ℝ) :=
  D t x y + D (t+2) x y = 2 * D (t+1) x y

lemma quiet_iff : quiet D t x y ↔ contrast (fun z => D z x y) t = 0 := by
  rw [quiet,contrast,sub_eq_zero,exp_eq_one_iff,sub_eq_zero]

lemma quiet_h (d : Five.Trace D) (p : 0 < t) (a : 0 < x) (b : 0 < y)
    (e : ∀ᶠ z in 𝓝 x, quiet D t z y) (m : 0 < u) : quiet D t u y :=
  extend_line (f:=fun z => D t z y) (g:=fun z => D (t+2) z y) (h:=fun z => D (t+1) z y)
    (horizontal d p b).choose_spec
    (horizontal d (by positivity : 0 < t+2) b).choose_spec
    (horizontal d (by positivity : 0 < t+1) b).choose_spec a e m

lemma quiet_v (d : Five.Trace D) (p : 0 < t) (a : 0 < x) (b : 0 < y)
    (e : ∀ᶠ z in 𝓝 y, quiet D t x z) (m : 0 < u) : quiet D t x u :=
  extend_line (vertical d p a).choose_spec
    (vertical d (by positivity : 0 < t+2) a).choose_spec
    (vertical d (by positivity : 0 < t+1) a).choose_spec b e m

end YMCS.Marked.Stress
end
