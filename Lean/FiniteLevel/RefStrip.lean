import RefTelescoping
/-!
# The exact energy of the closed current of a one-link-wide rectangle
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier.Strip
open FiveBox Torus
variable {L : ℕ+} {m p q : ℕ}


lemma coincidence (a : p < L.val) (b : q < L.val) :
    axial L p q = 0 ↔ p = q := by
  rw [axial,sub_eq_zero]
  refine ⟨fun h => ?_,fun e => by rw [e]⟩
  have e := congrArg (fun x : Point L => (x 2).val) h
  simp [alongZ,Pi.smul_apply,stepVec,nsmul_eq_mul,ZMod.val_natCast] at e
  change p % L.val = q % L.val at e
  rwa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at e

lemma across (L : ℕ+) (p q : ℕ) :
    2*stencil 0 (axial L p q) + stencil 2 (axial L p q) =
    (if axial L p q = 0 then 1 else 0) - 1/(L:ℂ)^3 := by
  rw [← laplace_green,laplace,Fin.sum_univ_three,two_mul]
  exact congrArg (fun z => stencil 0 (axial L p q) + z + stencil 2 (axial L p q))
    (transverse L p q).symm

theorem summed (a : m ≤ L.val) :
    2*sides L 0 m + sides L 2 m = (m:ℂ) - (m:ℂ)^2/(L:ℂ)^3 := by
  simp only [sides,mul_sum,← sum_add_distrib,across]
  have s (p : ℕ) (h : p ∈ range m) :
      (∑ q ∈ range m, if axial L p q = 0 then (1:ℂ) else 0) = 1 := by
    rw [sum_eq_single_of_mem p h]
    · simp [axial]
    intro q j b
    rw [if_neg (mt (coincidence ((mem_range.mp h).trans_le a)
      ((mem_range.mp j).trans_le a)).mp (Ne.symm b))]
  simp only [sum_sub_distrib, sum_const,card_range,nsmul_eq_mul]
  rw [sum_congr rfl s]
  simp only [sum_const,card_range,nsmul_eq_mul]
  ring

/-- The two long sides plus the two closing links, in one color. -/
def energy (L : ℕ+) (m : ℕ) :=
  sides L 0 m + 2*(propagator (0:Point L)-propagator (alongZ L m))

theorem exact_energy (a : m ≤ L.val) :
    energy L m = ((m:ℂ) - (m:ℂ)^2/(L:ℂ)^3)/2 +
      (propagator (0:Point L)-propagator (alongZ L m)) := by
  have h := summed a
  rw [ends] at h
  unfold energy
  linear_combination h/2

#print axioms coincidence
#print axioms across
#print axioms summed
#print axioms exact_energy

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier.Strip
