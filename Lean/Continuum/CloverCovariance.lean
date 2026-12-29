import CloverLoops
import CloverSpin

/-! Half-turn covariance of the actual plaquettes, energy and clover. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Matrix WilsonFree
open scoped ComplexConjugate
namespace Half
variable (k₀ : Axis)

lemma flip_twice (i : Axis) (s : Bool) : flip k₀ i (flip k₀ i s) = s := by
  by_cases h : i = k₀ <;> simp [flip,h]

def switches (i : Axis) : Bool ≃ Bool :=
  ⟨flip k₀ i,flip k₀ i,flip_twice k₀ i,flip_twice k₀ i⟩

lemma orient_mirror (i j : Axis) (s t : Bool) (v : SU) :
    orient s t v =
      if (i=k₀ ↔ j=k₀) then orient (flip k₀ i s) (flip k₀ j t) v
      else (orient (flip k₀ i s) (flip k₀ j t) v)⁻¹ := by
  by_cases a : i=k₀ <;> by_cases b : j=k₀ <;> cases s <;> cases t <;>
    simp [a,b,orient,flip]

lemma normal (i : Axis) : (i+1=k₀ ↔ i+2=k₀) ↔ i=k₀ := by
  fin_cases i <;> fin_cases k₀ <;> decide

lemma leaf_mirror (U : Field N) (x : Site N) (i : Axis) (s t : Bool) :
    leaf (rotateLinks k₀ U) x (i+1) (i+2) s t =
      maybeInv k₀ i (leaf U (mirror k₀ x) (i+1) (i+2) (flip k₀ (i+1) s) (flip k₀ (i+2) t)) := by
  rw [oriented,loop_mirror,orient_mirror k₀ (i+1) (i+2)]
  simp only [normal,maybeInv,oriented]

lemma clover_mirror (U : Field N) (x : Site N) (i : Axis) :
    clover (rotateLinks k₀ U) x i =
      if i=k₀ then clover U (mirror k₀ x) i else -clover U (mirror k₀ x) i := by
  let f := fun s t => leafSine (leaf U (mirror k₀ x) (i+1) (i+2) s t)
  have e : (∑ s : Bool, ∑ t : Bool, f (flip k₀ (i+1) s) (flip k₀ (i+2) t)) =
      ∑ s : Bool, ∑ t : Bool, f s t := by
    refine Fintype.sum_equiv (switches k₀ (i+1)) _ _ fun s => ?_
    exact Fintype.sum_equiv (switches k₀ (i+2)) _ _ fun t => rfl
  have v (u : SU) : leafSine u⁻¹ = -leafSine u := by rw [leafSine,leafSine,inv_inv,neg_sub]
  unfold clover
  by_cases b : i=k₀
  · simp only [leaf_mirror,maybeInv,if_pos b]
    exact congrArg ((8*Complex.I)⁻¹ • ·) e
  simp only [leaf_mirror,maybeInv,if_neg b,v,Finset.sum_neg_distrib,smul_neg]
  exact congrArg (fun z => -((8*Complex.I)⁻¹ • z)) e

lemma trace_same (i : Axis) (g : SU) : (maybeInv k₀ i g).val.trace = g.val.trace := by
  unfold maybeInv
  split
  · rfl
  rw [show (g⁻¹).val = g.valᴴ from rfl,trace_conjTranspose,real_trace]

lemma leaf_trace (U : Field N) (x : Site N) (i j : Axis) (s t : Bool) :
    (leaf U x i j s t).val.trace =
      (face U (back (back x j t) i s) i j).val.trace := by
  unfold leaf
  exact conjugated_trace _ _

def backEquiv (N : Shape) (i : Axis) (s : Bool) : Site N ≃ Site N :=
  if s then Equiv.subRight (Pi.single i 1) else Equiv.refl _

lemma back_apply (i : Axis) (s : Bool) (x : Site N) : backEquiv N i s x = back x i s := by
  cases s <;> rfl

theorem energy_mirror (U : Field N) : energy (rotateLinks k₀ U) = energy U := by
  unfold energy
  rw [Finset.sum_comm,Finset.sum_comm (s := (univ : Finset (Site N))) (t := univ)]
  apply sum_congr rfl
  intro i _
  let s := flip k₀ (i+1) false
  let t := flip k₀ (i+2) false
  let e := ((pointMap (N := N) k₀).trans (backEquiv N (i+2) t)).trans (backEquiv N (i+1) s)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have l := congrArg (fun z : SU => z.val.trace) (leaf_mirror k₀ U x i false false)
  simp only [trace_same,leaf_trace] at l
  have f : e x = back (back (mirror k₀ x) (i+2) t) (i+1) s := by
    simp only [e,Equiv.trans_apply,back_apply]
    rfl
  rw [f]
  exact congrArg (fun z : ℂ => 1-z.re/2) l

theorem density_mirror (U : Field N) (β : ℝ) (k : ℤ) :
    density β k (rotateLinks k₀ U) = density β k U := by
  simp only [density,Torus.gauge,energy_mirror,determinant,invariant_det]

end Half

end YMCS.Marked
end
