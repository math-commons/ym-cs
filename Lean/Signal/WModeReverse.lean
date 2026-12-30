import WModeHankel
/-! Reversing the lag exchanges opposite momenta. One of them gains over the midpoint. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {β θ c : ℝ} {a : ℕ} {t u : ℤ}

lemma kernel_turn (x y : Plane.Base N) :
    kernel N β k a ((N 2).val-t) (x-y) = kernel N β k a t (y-x) := by
  let C := fun i : ℕ => if i=0 then atPlace x a else atPlace y a
  have h := across_turn (β:=β) (k:=k) C 0 1 t
  rw [show C 0 = atPlace x a from rfl,show C 1 = atPlace y a from rfl,
    displacement,displacement] at h
  exact congrArg (·-1) h

lemma opposite (m : Index) (x : Plane.Base N) :
    weights N (wave (-m)) x = conj (weights N (wave m) x) := by
  simp only [weights,wave,ContinuousMap.coe_mk,Pi.neg_apply,map_div₀,map_natCast,
    fourier_neg,map_mul]

theorem turn (m : Index) :
    signal N β k a ((N 2).val-t) (wave m) = signal N β k a t (wave (-m)) := by
  rw [signal,signal,stencil,stencil,sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [kernel_turn,opposite,opposite,starRingEnd_self_apply]
  ring

def gain (N : Shape) (β : ℝ) (k a : ℕ) (t : ℤ) (m : Index) :=
  (signal N β k a t (wave m)).re - (signal N β k a ((N 2).val/2) (wave m)).re

lemma gain_opposite (p : Priced N β k a θ) (i : 0 < t) (j : t < (N 2).val) (m : Index) :
    -gain N β k a t m ≤ gain N β k a t (-m) := by
  obtain ⟨n,h⟩ := p.box 2
  unfold endIndex at h
  have e : ((N 2).val:ℤ) - ((N 2).val:ℤ)/2 = ((N 2).val:ℤ)/2 := by omega
  have q := turn (N:=N) (β:=β) (k:=k) (a:=a) (t:=((N 2).val:ℤ)/2) m
  rw [e] at q
  have b := midpoint p (wave m) i j
  rw [turn] at b
  rw [gain,gain,← q]
  linarith only [b]

lemma size_gain (p : Priced N β k a θ) (d : 0 < c) (w : inter (N 2).val c t)
    (h : inter (N 2).val c ((N 2).val/2)) (m : Index) :
    ‖coefficient (diff N β k a t ((N 2).val/2)) (character N m)‖ =
      |gain N β k a t m| := by
  have e : (gain N β k a t m:ℂ) = coefficient (diff N β k a t ((N 2).val/2)) (character N m) := by
    rw [diff_frequency,gain]
    apply Complex.ext
    · rw [Complex.ofReal_re,Complex.sub_re]
    rw [Complex.ofReal_im,Complex.sub_im,← (Complex.nonneg_iff.mp (real_power p d w m)).2,
      ← (Complex.nonneg_iff.mp (real_power p d h m)).2,sub_zero]
  rw [← e,Complex.norm_real,Real.norm_eq_abs]

#print axioms gain_opposite
#print axioms size_gain

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
