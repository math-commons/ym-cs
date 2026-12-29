import TorusStressStillBox
/-! An observed nonzero derivative of the subtracted log trace rules out a pure volume form. -/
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

lemma volume_apply (l : L ∈ sizes)
    (v : ∀ t x y : ℝ, 0 < t → 0 < x → 0 < y → rect P t x y = log d + t*x*y*z) :
    P L = log d + (∏ j, L j)*z := by
  have e := v _ _ _ (l 2) (l 0) (l 1)
  rw [rect,eta_cell] at e
  rw [e,Fin.prod_univ_three]
  ring

lemma volumeForm.stress_zero (a : volumeForm P) (h : Regular P) (l : L ∈ sizes)
    (p : 0 < t) : stress P L t = 0 := by
  obtain ⟨d,z,_,v⟩ := a
  have m : HasDerivAt (pressure P L) 0 t := by
    refine (hasDerivAt_const t (log d - (∏ j, L j)*log d)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds p] with r q
    rw [pressure,volume_apply (L:=fun j => L j/r) (fun j => div_pos (l j) q) v,
      volume_apply (L:=fun _ => 1/r) (fun _ => div_pos one_pos q) v]
    simp only [Fin.prod_univ_three]
    ring
  exact (h.pressure_at l p).unique m

def sheetWitness (k : ℤ) :=
  ∃ L ∈ sizes, ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ q in approach thermalNode L, ε ≤ |sheetRead k q|

lemma sheetWitness.live (w : sheetWitness k) (f : Replicas.Profile k P) (h : Regular P) :
    (sounds P).Nonempty := by
  by_contra v
  have a := silent.volume v h
  obtain ⟨L,e,ε,p,b⟩ := w
  have i := (sheet_limit f h e).abs
  rw [a.stress_zero h e one_pos,abs_zero] at i
  obtain ⟨q,m,n⟩ := (b.and_eventually (i.eventually (gt_mem_nhds p))).exists
  exact n.not_ge m

end YMCS.Marked.Stress
end
