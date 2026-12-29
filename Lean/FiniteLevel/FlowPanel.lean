import FlowLocal
/-!
# Thermal ratios and their radial response at fixed lattice counts
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

open FiveBox.LocalDet

def volume (B : FiveBox.Schedule) (n j : ℕ) :=
  BulkFree.volume (B.lattice (panel n 1) j)

def ratioLog (k : ℤ) (B : FiveBox.Schedule) (n j : ℕ) (β : ℝ) :=
  2*log (Z (B.lattice (panel n 1) j) β k).re -
    log (Z (B.lattice (panel n 2) j) β k).re

def response (k : ℤ) (B : FiveBox.Schedule) (n j : ℕ) (β : ℝ) :=
  2 * volume B n j * β * (siteMean k (B.lattice (panel n 2) j) β -
    siteMean k (B.lattice (panel n 1) j) β)

lemma copies (B : FiveBox.Schedule) (n j : ℕ) :
    BulkFree.volume (B.lattice (panel n 2) j) = 2*volume B n j := by
  simp only [volume,BulkFree.volume,Site,Fintype.card_pi,ZMod.card]
  simp only [Axis,Fin.prod_univ_three]
  change (↑((B.side j (width n)).val * (B.side j (width n)).val * (B.side j 2).val):ℝ) =
    2 * ↑((B.side j (width n)).val * (B.side j (width n)).val * (B.side j 1).val)
  rw [B.side_exact j two_pos,B.side_exact j one_pos]
  push_cast
  ring

theorem scale_derivative (k : ℤ) (B : FiveBox.Schedule) (n j : ℕ) (p : 0 < β) (x : ℝ) :
    HasDerivAt (fun t => ratioLog k B n j (β*exp t)) (response k B n j (β*exp x)) x := by
  let t := β * exp x
  have u : 0 ≤ t := (mul_pos p (exp_pos x)).le
  let N := B.lattice (panel n 1) j
  let M := B.lattice (panel n 2) j
  have h := (((derivative N k u).const_mul 2).sub (derivative M k u)).comp x
    ((Real.hasDerivAt_exp x).const_mul β)
  have v : -energySum k M t = -(2 * volume B n j * siteMean k M t) := by
    rw [origin,copies]
  rw [v,origin] at h
  convert h using 1 <;> try rfl
  unfold response t N M volume
  ring

theorem secant (k : ℤ) (B : FiveBox.Schedule) (n j : ℕ) (p : 0 < β) :
    ∃ x ∈ Set.Ioo β (2*β), response k B n j x * log 2 =
      ratioLog k B n j (2*β) - ratioLog k B n j β := by
  have i : 0 < log 2 := Real.log_pos (by norm_num)
  have h := scale_derivative k B n j p
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope _ _ i
    (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => h t)
  refine ⟨β*exp s,⟨lt_mul_of_one_lt_right p (Real.one_lt_exp_iff.mpr hs.1),?_⟩,?_⟩
  · rw [mul_comm 2]
    exact mul_lt_mul_of_pos_left ((Real.exp_lt_exp.mpr hs.2).trans_eq (Real.exp_log two_pos)) p
  simp only [sub_zero,Real.exp_zero,mul_one,Real.exp_log two_pos,mul_comm β 2] at e
  exact (eq_div_iff i.ne').mp e

#print axioms copies
#print axioms scale_derivative
#print axioms secant

end YMCS.Marked.FiniteLevel.Flow
