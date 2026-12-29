import TorusStressStillForce
/-! Moving the multiplier can be expressed by comparing two unit-multiplier stresses. -/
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

lemma radial_rescale (P : Period → ℝ) (L : Period) (p : 0 < t) :
    radial P (fun j => L j/t) 1 = t * radial P L t := by
  simp only [radial,div_one,one_pow]
  field_simp

lemma stress_rescale (P : Period → ℝ) (L : Period) (p : 0 < t) :
    stress P (fun j => L j/t) 1 - (∏ j, L j)*stress P (fun _ => 1/t) 1 =
      t * stress P L t := by
  have u := radial_rescale P (fun _ => 1) p
  simp only [stress,radial_rescale P L p,u,Fin.prod_univ_three]
  ring

lemma sheet_zero (n : ¬sheetWitness k) (f : Replicas.Profile k P) (h : Regular P)
    (l : L ∈ sizes) : stress P L 1 = 0 := by
  by_contra e
  letI : (approach (thermalNode (R:=1)) L).NeBot := thermal_samples one_pos _ l
  have a := abs_pos.mpr e
  exact n ⟨L,l,_,half_pos a,((sheet_limit f h l).abs.eventually
    (lt_mem_nhds (half_lt_self a))).frequently.mono fun _ d => d.le⟩

lemma stress_vanish (n : ¬sheetWitness k) (f : Replicas.Profile k P) (h : Regular P)
    (l : L ∈ sizes) (p : 0 < t) : stress P L t = 0 := by
  have g := stress_rescale P L p
  rw [sheet_zero n f h (L:=fun j => L j/t) (fun j => div_pos (l j) p),
    sheet_zero n f h (L:=fun _ => 1/t) (fun _ => div_pos one_pos p),mul_zero,sub_zero] at g
  exact (mul_eq_zero.mp g.symm).resolve_left p.ne'

theorem pressure_flat (n : ¬sheetWitness k) (f : Replicas.Profile k P) (h : Regular P)
    (l : L ∈ sizes) (p : 0 < t) : pressure P L t = pressure P L 1 := by
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (s:=Set.Ioi (0:ℝ)) isPreconnected_Ioi
    (fun _ j => (h.pressure_at l j).differentiableAt.differentiableWithinAt)
    (fun _ j => (h.pressure_at l j).deriv.trans (stress_vanish n f h l j)) p (show (0:ℝ)<1 from one_pos)

end YMCS.Marked.Stress
end
