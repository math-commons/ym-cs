import ThinCut

/-!
# One subset or a bounded entropy tilt of a single cut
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

def Selected (A : Matrix I I ℂ) (b u : ℝ) :=
  ∃ (κ : Type) (_ : Fintype κ) (F : FieldM κ I) (ν : κ → ℝ) (v : ℝ),
    PositiveCuts F ∧ ∑ x, F x = A ∧ Law ν ∧ Estimate ν (posterior F) v ∧
      softness ν (posterior F) + v + b ≤ 1 ∧ Transfers (probability F) ν b u

def Tilt (A : Matrix I I ℂ) (b C : ℝ) :=
  ∃ (κ : Type) (_ : Fintype κ) (F : FieldM κ I) (ν : κ → ℝ) (v : ℝ),
    PositiveCuts F ∧ ∑ x, F x = A ∧ Law ν ∧ Estimate ν (posterior F) v ∧
      softness ν (posterior F) + v + b ≤ 1 ∧ Dominated (probability F) ν ∧
      cost (probability F) ν ≤ C

theorem Tilt.selected {A : Matrix I I ℂ} (y : Tilt A b C) (i : 0 < b) (j : 0 ≤ C) :
    Selected A b (exp (-((C+1)/b))) := by
  obtain ⟨κ,_,F,ν,v,s,h,p,f,t,d,e⟩ := y
  exact ⟨κ,_,F,ν,v,s,h,p,f,t,entropy_flat s.law p d i j e⟩

theorem Selected.share (p : 0 < n) (y : Selected (H.T^n) b u) (j : 0 < u) :
    Share H n (1/u) := by
  obtain ⟨_,_,_,_,_,s,e,h,f,i,t⟩ := y
  simpa only [Nat.cast_one] using Capture.selected p s e j
    (local_purity h s.states s.unit f i) t

theorem Tilt.share (p : 0 < n) (y : Tilt (H.T^n) b C) (i : 0 < b) (j : 0 ≤ C) :
    Share H n (exp ((C+1)/b)) := by
  simpa only [one_div,exp_neg,inv_inv] using (y.selected i j).share p (exp_pos _)

theorem direct {A : Matrix I I ℂ} (s : PositiveCuts F₀) (h : ∑ i, F₀ i = A)
    (e : b ≤ operatorPurity A) : Tilt A b 0 := by
  subst A
  refine ⟨κ,_,F₀,_,fluct (probability F₀) (posterior F₀),s,rfl,s.law,?_,?_,fun _ t => t,?_⟩
  · apply Estimate.direct
    rw [matrix_variance s.law]
    linarith
  · linarith only [s.impurity,e]
  simp [cost]

#print axioms Tilt.selected
#print axioms Selected.share
#print axioms Tilt.share
#print axioms direct

end YMCS.Five.Exterior.OneSquare.Thin
