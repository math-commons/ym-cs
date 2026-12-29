import TorusStressStill
/-! Collapse of the signal on an open set forces a single integer multiplicity and only a common volume term on all positive rectangular tori. -/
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

lemma silent.factor (a : silent P) (h : Regular P) (S : Spectrum (rect P))
    (p : 0 < t) (u : 0 < x) (v : 0 < y) :
    rect P t x y - log (groundCount S (1,1)) =
      t * (rect P 1 x y - log (groundCount S (1,1))) := by
  have e : (x,y) ∈ spatial := ⟨u,v⟩
  have c := S.heat _ _ u v
  have l := only_ground c (counted c) (a.empty S e) p
  have i := only_ground c (counted c) (a.empty S e) one_pos
  rw [← a.count h S e]
  change rect P t x y - log (multiplicity (S.L x y)) =
    t * (rect P 1 x y - log (multiplicity (S.L x y)))
  rw [l,i]
  ring

def volumeForm (P : Period → ℝ) : Prop :=
  ∃ (d : ℕ) (z : ℝ), 0 < d ∧ ∀ t x y : ℝ, 0 < t → 0 < x → 0 < y →
    rect P t x y = log d + t*x*y*z

theorem silent.volume (a : silent P) (h : Regular P) : volumeForm P := by
  obtain ⟨S⟩ := spectra h.trace
  let d := groundCount S (1,1)
  refine ⟨d,rect P 1 1 1 - log d,(counted (S.heat _ _ one_pos one_pos)).1,?_⟩
  intro t x y p u v
  rw [← sub_eq_iff_eq_add',a.factor h S p u v,h.trace.turn one_pos u v,
    a.factor h S v one_pos u,h.trace.turn one_pos one_pos u,
    a.factor h S u one_pos one_pos]
  unfold d
  ring

theorem volume_quiet (a : volumeForm P) : silent P := by
  obtain ⟨d,z,_,v⟩ := a
  rintro ⟨w,e,q⟩
  have l : quiet (rect P) 1 w.1 w.2 := by
    unfold quiet
    rw [v _ _ _ one_pos e.1 e.2,v _ _ _ (by norm_num : (0:ℝ)<1+2) e.1 e.2,
      v _ _ _ (by norm_num : (0:ℝ)<1+1) e.1 e.2]
    ring
  exact q.ne' (quiet_iff.mp l)

end YMCS.Marked.Stress
end
