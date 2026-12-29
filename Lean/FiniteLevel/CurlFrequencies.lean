import CurlTrial
/-!
# Enumeration of the full character group in the project Fourier convention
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

abbrev Grid (L : ℕ+) := Fin L × Fin L × Fin L
def pitchOf (r : Grid L) := pitch r.1 r.2.1 r.2.2
def charOf (r : Grid L) := tone L (pitchOf r)
def stiffness (r : Grid L) := denom L r.1 r.2.1 r.2.2

lemma phase_inj {i j : Fin L} (h : phase L i = phase L j) : i = j := by
  have e : angle L ((j.val:ℤ)-i.val) = 1 := by
    rw [sub_eq_add_neg,Momentum.add,← Momentum.angle_star]
    exact (congrArg (· * conj (phase L i)) h.symm).trans (unit _ _)
  exact Fin.ext ((Nat.modEq_iff_dvd.mpr ((Momentum.primitive L.prop _).mp e)).eq_of_lt_of_lt
    i.isLt j.isLt)

lemma grid_count (L : ℕ+) : Fintype.card (Point L) = L.val^3 := by
  simp only [Point,Site,Fintype.card_pi,ZMod.card]
  simp [Torus.cube,Axis]

lemma enumerate (L : ℕ+) : Function.Bijective (@charOf L) := by
  rw [Fintype.bijective_iff_injective_and_card,AddChar.card_eq,grid_count]
  constructor
  · rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
    have g (a : Axis) : phase L (pitch i j k a) = phase L (pitch i' j' k' a) := by
      rw [← tone_step,← tone_step]
      exact congrArg (fun p : Cells.Mode (Torus.cube L) => p (stepVec L a)) h
    exact Prod.ext (phase_inj (g 0) : i = i')
      (Prod.ext (phase_inj (g 1) : j = j') (phase_inj (g 2) : k = k'))
  simp [Grid]
  ring

lemma all_tones (x : Point L) :
    ∑ r : Grid L, charOf r x = if x = 0 then (L:ℂ)^3 else 0 := by
  rw [(enumerate L).sum_comp (fun p => p x),AddChar.sum_apply_eq_ite,grid_count]
  push_cast
  rfl

lemma diff_tone (r : Grid L) (a : Axis) :
    Cells.diffSymbol (charOf r) a = slope L (pitchOf r a) := by
  change tone L (pitchOf r) (stepVec L a) - 1 = _
  rw [tone_step,slope]

#print axioms grid_count
#print axioms enumerate
#print axioms all_tones
#print axioms diff_tone

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
