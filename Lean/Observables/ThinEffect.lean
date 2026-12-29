import ThinLaw

/-!
# A local effect for a reweighted family of positive cut states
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

def Capture (ρ : κ → ℝ) (F : FieldM κ I) (m : ℕ) (b : ℝ) :=
  ∃ E : Matrix I I ℂ, E.PosSemidef ∧ (1-E).PosSemidef ∧ E.trace.re ≤ m ∧
    b ≤ (E*avg ρ F).trace.re

omit [Fintype κ] in
lemma response (f : ∀ i, (F₀ i).PosSemidef) (h : ∀ i, (F₀ i).trace.re = 1)
    (e : E₀.PosSemidef) (w : (1-E₀).PosSemidef) (i : κ) :
    0 ≤ (E₀*F₀ i).trace.re ∧ (E₀*F₀ i).trace.re ≤ 1 := by
  have t := Words.trace_pair w (f i)
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,h] at t
  exact ⟨Words.trace_pair e (f i),sub_nonneg.mp t⟩

theorem Capture.change (y : Capture ν F₀ m b) (t : Transfers ρ ν b u)
    (f : ∀ i, (F₀ i).PosSemidef) (h : ∀ i, (F₀ i).trace.re = 1) : Capture ρ F₀ m u := by
  obtain ⟨E,i,j,l,v⟩ := y
  refine ⟨E,i,j,l,?_⟩
  rw [tr_mul_avg] at v ⊢
  exact t _ (response f h i j) v

theorem local_purity (j : Law ν) (f : ∀ i, (F₀ i).PosSemidef)
    (h : ∀ i, (F₀ i).trace.re = 1) (a : Estimate ν F₀ v) (e : softness ν F₀ + v + b ≤ 1) :
    Capture ν F₀ 1 b := by
  have x := avg_psd j f
  have d := avg_mass j h
  have y := trace_majorant x
  rw [d,one_smul] at y
  refine ⟨_,x,y,by simp [d],?_⟩
  linarith only [e,purity_split j h,a.bound j (fun i => (f i).1)]

theorem local_cover (h : ∀ i, (F₀ i).trace.re = 1) (s : Cover ν P₀ F₀ D₀ c m)
    (a : Estimate ν P₀ v) (e : Integrated.bill ν P₀ D₀ c v + b ≤ 1) :
    Capture ν F₀ m b := by
  have u := s.integrated a
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,avg_mass s.law h] at u
  exact ⟨_,avg_psd s.law s.positive,avg_effect s.law s.bounded,s.budget,by linarith⟩

theorem local_groups (j : Law ν) (f : ∀ i, (F₀ i).PosSemidef)
    (h : ∀ i, (F₀ i).trace.re = 1) (s : GroupCost ν F₀ m v) (e : v+b ≤ 1) :
    Capture ν F₀ m b := by
  obtain ⟨E,i,k,l,u⟩ := s.effect f h
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,avg_mass j h] at u
  exact ⟨E,i,k,l,by linarith⟩

#print axioms response
#print axioms Capture.change
#print axioms local_purity
#print axioms local_cover
#print axioms local_groups

end YMCS.Five.Exterior.OneSquare.Thin
