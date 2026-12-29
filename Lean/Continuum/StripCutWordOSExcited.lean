import StripCutWordOSCriterion
import StripCutWordWitness
/-! A nonzero vector outside the fixed subspace exists exactly when the matrix law depends on time. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {A : Law}
variable {m : ℝ} {V : Mixed.Table}

def Excited (A : Law) := ∃ f : Space A, P f = 0 ∧ 0 < ‖f‖

lemma step_norm (A : Law) (i n : ℕ) :
    step A.data i n =
      ‖T ((n:ℝ≥0)/2) (center (state (anchor A i)))‖^2 -
      ‖T (((n+1:ℕ):ℝ≥0)/2) (center (state (anchor A i)))‖^2 := by
  obtain ⟨V,v,_⟩ := A.spectral.vacuum
  rw [anchor_energy v,anchor_energy v]
  simp only [Mixed.step,remainder,Pi.sub_apply,Complex.sub_re]
  ring

lemma step_bound (A : Law) (i : ℕ) :
    step A.data i 0 ≤ ‖center (state (anchor A i))‖^2 := by
  rw [step_norm,Nat.cast_zero,zero_div,T_zero]
  exact sub_le_self _ (sq_nonneg _)

lemma excited_of_dynamic (d : Dynamic A.data) : Excited A := by
  obtain ⟨i,h⟩ := A.spectral.detect one_pos d
  have p : 0 < step A.data i 0 := by norm_num [Mixed.step,sub_pos] at h ⊢; exact h
  refine ⟨_,P_center (state (anchor A i)),?_⟩
  exact lt_of_le_of_ne (norm_nonneg _) fun e => by
    have b := p.trans_le (step_bound A i)
    rw [← e] at b
    norm_num at b

lemma fixed_state (d : ¬ Dynamic A.data) (x : Point A) : P (state x) = state x := by
  obtain ⟨V,v,_⟩ := A.spectral.vacuum
  have b := add_pos x.pos x.pos
  have y : A.data (x.time+x.time) x.label x.label = V x.label x.label := by
    refine tendsto_nhds_unique tendsto_const_nhds ((v _ _).congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
    have e : A.data t = A.data (x.time+x.time) := by
      by_contra r
      exact d ⟨_,_,h,b,r⟩
    rw [e]
  have z := center_energy v x 0
  simp only [T_zero,NNReal.coe_zero,add_zero,remainder,Pi.sub_apply,y,
    sub_self,Complex.zero_re,sq_eq_zero_iff,norm_eq_zero,center,sub_eq_zero] at z
  exact z.symm

theorem excited_iff : Excited A ↔ Dynamic A.data := by
  refine ⟨?_,excited_of_dynamic⟩
  rintro ⟨f,h,p⟩
  by_contra d
  have u : P f = f :=
    total (P := fun g => P g = g) (isClosed_eq P.continuous continuous_id) (map_zero _)
      (fun x y a b => by rw [map_add,a,b]) (fun b x a => by rw [map_smul,a])
      (fixed_state d) f
  exact (norm_pos_iff.mp p) (u.symm.trans h)

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
