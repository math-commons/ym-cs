import TimeTarget
/-!
# An ordered free Wilson column problem
The index is site first. A separate row projection is used for each
column. Every projected free normal remainder is a strict contraction.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

def slot (x : Site N) := (Fintype.equivFin (Site N) x).val
def key (i : State N) := 4*slot i.1 + 2*i.2.2.val + i.2.1.val

lemma slot_inj : Function.Injective (slot (N:=N)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

lemma key_inj : Function.Injective (key (N:=N)) := by
  rintro ⟨x,c,s⟩ ⟨y,d,t⟩ h
  simp only [key] at h
  have c₁ : c.val < 2 := c.isLt
  have c₂ : d.val < 2 := d.isLt
  have s₁ : s.val < 2 := s.isLt
  have s₂ : t.val < 2 := t.isLt
  exact Prod.ext (slot_inj (by change slot x = slot y; omega))
    (Prod.ext (Fin.ext (by change c.val = d.val; omega)) (Fin.ext (by change s.val = t.val; omega)))

lemma key_lt {i j : State N} (v : slot i.1 < slot j.1) : key i < key j := by
  have c : i.2.1.val < 2 := i.2.1.isLt
  have d : i.2.2.val < 2 := i.2.2.isLt
  unfold key
  omega

def remainder (N : Shape) : Kernel N := 1 - (free N)ᴴ * free N

theorem strict (N : Shape) : ‖remainder N‖ ≤ 49/50 := by
  have h := SpectralGap.dirac (free N) (by norm_num : (0:ℝ) ≤ 1/5)
    (by norm_num) (bounded N) WilsonFree.lower
  exact h.trans (by norm_num)

def pick (j i : State N) : ℂ := if key i < key j then 1 else 0
def mask (j : State N) : Kernel N := Matrix.diagonal (pick j) * remainder N

lemma mask_norm (j : State N) : ‖mask j‖ ≤ 49/50 := by
  have u : ‖pick j‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold pick
    split <;> simp
  unfold mask
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    ((l2_opNorm_diagonal _).le.trans u)).trans (strict N))

lemma mask_range (j : State N) : FiniteRange (mask j) 2 := by
  intro i a h
  rw [mask,diagonal_mul,remainder,normal_range N i a (by linarith only [h]),mul_zero]

end LocalDet

#print axioms LocalDet.slot_inj
#print axioms LocalDet.key_inj
#print axioms LocalDet.key_lt
#print axioms LocalDet.strict
#print axioms LocalDet.mask_norm
#print axioms LocalDet.mask_range

end FiveBox
end YMCS.Marked.FiniteLevel
