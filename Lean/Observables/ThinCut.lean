import ThinEffect

/-!
# From a selected class of cuts to one state of the full transfer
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

theorem Capture.share (p : 0 < n) (s : PositiveCuts cuts) (e : ∑ x, cuts x = H.T^n)
    (j : 0 < b) (h : Capture (probability cuts) (posterior cuts) m b) :
    Share H n (m/b) := by
  obtain ⟨E,i,d,v,t⟩ := h
  have a := s.live
  rw [e] at a
  rw [s.mean,e,Integrated.normalize,Matrix.mul_smul,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul,← div_eq_inv_mul,le_div_iff₀ a] at t
  have g : 0 ≤ maximum H n := pow_nonneg (raw_nn _ _) _
  have y := t.trans (effect_cap (H:=H) (fun x => tick_rayleigh H n x) p g i d v)
  have z : 0 < maximum H n := pos_of_mul_pos_right ((mul_pos j a).trans_le y)
    (Nat.cast_nonneg _)
  rw [share_iff (by positivity) p z,div_mul_eq_mul_div,le_div_iff₀ j,mul_comm]
  exact y

theorem Capture.selected (p : 0 < n) (s : PositiveCuts cuts) (e : ∑ x, cuts x = H.T^n)
    (j : 0 < u) (h : Capture ν (posterior cuts) m b) (t : Transfers (probability cuts) ν b u) :
    Share H n (m/u) :=
  Capture.share p s e j (h.change t s.states s.unit)

theorem one_class (p : 0 < n) (s : PositiveCuts cuts) (e : ∑ x, cuts x = H.T^n)
    (h : Law ν) (f : Estimate ν (posterior cuts) v)
    (y : softness ν (posterior cuts) + v + b ≤ 1)
    (j : 0 < a) (i : 0 < b) (d : ∀ x, a*ν x ≤ probability cuts x) :
    Share H n (1/(a*b)) := by
  simpa only [Nat.cast_one] using Capture.selected p s e (mul_pos j i)
    (local_purity h s.states s.unit f y) (bounded_density d j.le b)

theorem entropy_cut (p : 0 < n) (s : PositiveCuts cuts) (e : ∑ x, cuts x = H.T^n)
    (h : Law ν) (f : Estimate ν (posterior cuts) v)
    (y : softness ν (posterior cuts) + v + b ≤ 1)
    (i : 0 < b) (d : Dominated (probability cuts) ν) (j : 0 ≤ C)
    (c : cost (probability cuts) ν ≤ C) :
    Share H n (exp ((C+1)/b)) := by
  have w := Capture.selected p s e (exp_pos _) (local_purity h s.states s.unit f y)
    (entropy_flat s.law h d i j c)
  simpa only [Nat.cast_one,one_div,exp_neg,inv_inv] using w

#print axioms Capture.share
#print axioms Capture.selected
#print axioms one_class
#print axioms entropy_cut

end YMCS.Five.Exterior.OneSquare.Thin
