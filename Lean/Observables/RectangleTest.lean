import RectangleCooling

/-!
# A gap versus entropy test at arbitrary time fractions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Rectangle
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D H K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

def surplus (f : ℝ → ℝ) (a b M : ℝ) := (1-a)*(M-renyi f a b)

def Test (P : Period → ℝ) (r : ℕ) (A D C : ℝ) :=
  ∃ R x y a b M X, 0 < R ∧ Fits A D x y ∧ 0 < a ∧ a < b ∧ b ≤ 1 ∧
    HeatList (fun t => box P R t x y) X ∧ thermal X 1 r ≤ exp (-M) ∧
    C ≤ surplus (fun t => box P R t x y) a b M

theorem criterion (q : 0 < r) (o : 1 < A) (u : A ≤ D) :
    ∃ C, ∀ {g₂ : ℝ} {k : ℤ} {P : Period → ℝ}, Candidate g₂ k P → 0 < g₂ →
      Test P r A D C → Stable (Stress.rect P) r := by
  obtain ⟨ε,e,h⟩ := positive q o u
  refine ⟨-log ε,?_⟩
  rintro g₂ k P a i ⟨R,x,y,s,t,M,X,l,d,m,c,j,w,b,z⟩
  apply h a i l d w
  apply (cooling w m c j b).trans
  rw [← le_log_iff_exp_le e]
  unfold surplus at z
  linarith only [z]

theorem unbounded (q : 0 < r) (o : 1 < A) (u : A ≤ D) (a : Candidate g₂ k P)
    (i : 0 < g₂) (l : ∀ C, Test P r A D C) : Stable (Stress.rect P) r := by
  obtain ⟨C,h⟩ := criterion q o u
  exact h a i (l C)

#print axioms criterion
#print axioms unbounded

end YMCS.Five.Exterior.OneSquare.Rectangle
