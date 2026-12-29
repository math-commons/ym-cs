import ThinWitness

/-!
# Positive trace share and a variance certificate are equivalent up to constants
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Thin
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Strip.Cutoff Slab.Integrated Slab.AlongTime.Window
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
variable {T₀ : Tower α prices g₂ k R 2 2}

variable {κ : Type} [Fintype κ] {ρ ν Y : κ → ℝ} {a c v : ℝ}

open Matrix Slab.AlongTime
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {F₀ P₀ D₀ : FieldM κ I}
variable {E₀ : Matrix I I ℂ} {cuts : FieldM κ H.J}

lemma principal_lower (H : Strip.Cutoff.Panel) (p : 0 < n) :
    maximum H n ≤ (H.T^n).trace.re :=
  le_hasSum (raw_sum H p) 0 fun i _ => pow_nonneg (raw_nn _ i) _

lemma Share.live (p : 0 < n) (h : Share H n C) : 0 < (H.T^n).trace.re := by
  obtain ⟨x,j,t,_⟩ := h
  have e := tick_rayleigh H n x
  rw [j,one_pow,mul_one] at e
  exact (t.trans_le e).trans_le (principal_lower H p)

lemma Share.purity (p : 0 < n) (h : Share H n C) (c : 0 < C) :
    (1/C)^2 ≤ operatorPurity (H.T^n) := by
  have a := h.live p
  obtain ⟨x,j,t,v⟩ := h
  have e := tick_rayleigh H n x
  rw [j,one_pow,mul_one] at e
  have g : (1/C)*(H.T^n).trace.re ≤ maximum H n := by
    rw [one_div,inv_mul_le_iff₀ c]
    exact v.trans (mul_le_mul_of_nonneg_left e c.le)
  rw [operatorPurity,le_div_iff₀ (by positivity),← mul_pow,← pow_add]
  refine (pow_le_pow_left₀ (by positivity) g 2).trans ?_
  rw [maximum,sq,← pow_add]
  exact principal_lower H (by omega)

theorem Share.tilt (p : 0 < n) (h : Share H n C) (c : 0 < C) :
    Tilt (H.T^n) ((1/C)^2) 0 := by
  have e : ∑ _ : Unit, H.T^n = H.T^n := by simp
  exact direct ⟨fun _ => H.positive.pow _,by rw [e];exact h.live p⟩ e (h.purity p c)

def Testing (α prices : ℕ → ℝ) (g : ℝ) (k : ℤ) (t b C : ℝ) :=
  ∃ R : ℝ, 0 < R ∧ ∃ T : Tower α prices g k R 2 2,
    ∃ᶠ i in atTop, Tilt ((T.panel i).T^ticksAt α R t i) b C

theorem Testing.one (a : Testing α prices g₂ k t b C) (i : 0 < b) (j : 0 ≤ C) :
    OneState α prices g₂ k t (exp ((C+1)/b)) := by
  obtain ⟨R,v,T,h⟩ := a
  exact ⟨R,v,T,h.mono fun _ w => w.share (positive_ticks ..) i j⟩

theorem tilt_of_trial (a : OneState α prices g₂ k t C) (j : 0 < C) :
    Testing α prices g₂ k t ((1/C)^2) 0 := by
  obtain ⟨R,v,T,h⟩ := a
  exact ⟨R,v,T,h.mono fun i w => Share.tilt (positive_ticks α R t i) w j⟩

#print axioms principal_lower
#print axioms Share.live
#print axioms Share.purity
#print axioms Share.tilt
#print axioms Testing.one
#print axioms tilt_of_trial

end YMCS.Five.Exterior.OneSquare.Thin
