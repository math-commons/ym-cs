import CurlFrequencies
/-!
# Removal of the harmonic subspace and strict positivity on its complement
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

open Torus
variable {L : ℕ+}

variable {a b : Axis} {x : Point L}

lemma static_tone (L : ℕ+) : charOf (0 : Grid L) = 0 := by
  ext x
  change (∏ a, phase L (pitchOf (0 : Grid L) a) ^ (x a).val) = 1
  refine prod_eq_one fun a _ => ?_
  fin_cases a <;> simp [pitchOf,pitch,phase,Momentum.angle]

lemma char_zero (r : Grid L) : charOf r = 0 ↔ r = 0 := by
  rw [← static_tone L]
  exact (enumerate L).injective.eq_iff

lemma omega_eq (j : Fin L) : omega L j = 0 ↔ j = 0 := by
  constructor
  · intro e
    by_contra g
    have a : j.val ≠ 0 := by simpa using g
    exact (omega_pos (Nat.pos_of_ne_zero a) j.isLt).ne' e
  rintro rfl
  simp [omega_zero]

lemma stiff_zero (r : Grid L) : stiffness r = 0 ↔ r = 0 := by
  rcases r with ⟨i,j,k⟩
  have a := omega_nn L i
  have b := omega_nn L j
  have c := omega_nn L k
  change omega L i + omega L j + omega L k = 0 ↔ _
  constructor
  · intro g
    have g₁ := (omega_eq i).mp (by linarith)
    have g₂ := (omega_eq j).mp (by linarith)
    have g₃ := (omega_eq k).mp (by linarith)
    subst i j k
    rfl
  intro e
  change (i,j,k) = (0,0,0) at e
  obtain ⟨rfl,w⟩ := Prod.mk.inj e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
  simp [omega_zero]

lemma stiff_pos (r : Grid L) (g : r ≠ 0) : 0 < stiffness r := by
  have h : 0 ≤ stiffness r :=
    add_nonneg (add_nonneg (omega_nn _ _) (omega_nn _ _)) (omega_nn _ _)
  exact lt_of_le_of_ne h (Ne.symm (mt (stiff_zero r).mp g))

#print axioms static_tone
#print axioms char_zero
#print axioms stiff_zero
#print axioms stiff_pos

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
