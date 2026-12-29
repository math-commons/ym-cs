import CutCoordinates

/-!
# Cut an arbitrary positive transfer power in its original coordinates
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Matrix
open scoped ComplexOrder MatrixOrder
open Strip.Cutoff
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C Q P : Matrix I I ℂ} {d : ℝ}

variable {ι : Type} [Fintype ι] {U : FieldM ι I} {m r : ℕ}

def middle (U : FieldM ι I) (A : Matrix I I ℂ) (m : ℕ) (x : ι) :=
  (CFC.sqrt A ^ (m-1)) * U x * (CFC.sqrt A ^ (m-1))ᴴ

lemma middle_sum (p : A.PosSemidef) (e : ∑ x, U x = A) (h : 0 < m) :
    (∑ x, middle U A m x) = A ^ m := by
  let X := CFC.sqrt A
  have q : X.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have s : X ^ 2 = A := CFC.sq_sqrt A
  unfold middle
  rw [← Matrix.sum_mul,← Matrix.mul_sum,e,(q.pow _).1.eq]
  change X^(m-1) * A * X^(m-1) = A^m
  rw [← s,← pow_add,← pow_add,← pow_mul,show m-1+2+(m-1)=2*m by omega]

theorem middle_cuts (p : A.PosSemidef) (a : ∀ x, (U x).PosSemidef)
    (e : ∑ x, U x = A) (h : 0 < m) (l : 0 < (A^m).trace.re) :
    PositiveCuts (middle U A m) :=
  ⟨fun x => (a x).mul_mul_conjTranspose_same _,by rwa [middle_sum p e h]⟩

def LocalBand (A : Matrix I I ℂ) (r : ℕ) (d : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (U : FieldM ι I), PositiveCuts U ∧ (∑ x, U x) = A ∧
    (GroupCost (probability U) (posterior U) r d ∨
      ∃ (P D : FieldM ι I) (c v : ℝ),
      Cover (probability U) P (posterior U) D c r ∧ Estimate (probability U) P v ∧
      bill (probability U) P D c v ≤ d)

theorem LocalBand.effect (w : LocalBand A r d) :
    ∃ P : Matrix I I ℂ, P.PosSemidef ∧ (1-P).PosSemidef ∧ P.trace.re ≤ r ∧
      (1-d)*A.trace.re ≤ (P*A).trace.re := by
  obtain ⟨ι,_,U,s,rfl,k⟩ := w
  have l : ∃ P : Matrix I I ℂ, P.PosSemidef ∧ (1-P).PosSemidef ∧ P.trace.re ≤ r ∧
      ((1-P)*avg (probability U) (posterior U)).trace.re ≤ d := by
    rcases k with g|⟨P,_,_,_,y,b,c⟩
    · exact g.effect s.states s.unit
    exact ⟨_,avg_psd s.law y.positive,avg_effect s.law y.bounded,y.budget,
      (y.integrated b).trans c⟩
  obtain ⟨P,j,a,v,b⟩ := l
  refine ⟨P,j,a,v,?_⟩
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,avg_mass s.law s.unit,s.mean,
    normalize,Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    sub_le_comm,← div_eq_inv_mul,le_div_iff₀ s.live] at b
  exact b

variable {K : Strip.Cutoff.Panel} {δ : ℝ}

theorem LocalBand.trial (w : LocalBand (K.T^m) r d) (u : 0 < δ) (c : ℝ) (v : 0 < m) :
    TrialLoss (Strip.Cutoff.power (weights K c δ) (δ*m)) r d := by
  obtain ⟨_,a,b,j,k⟩ := w.effect
  exact unpriced_trial a b j u c v k

#print axioms middle_sum
#print axioms middle_cuts
#print axioms LocalBand.effect
#print axioms LocalBand.trial

end YMCS.Five.Exterior.Slab.Integrated
