import RectangleReverse

/-!
# The least thermal rank from the transfer and entropy on one rectangle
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

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

theorem exact_criterion (q : 0 < r) (o : 1 < A) (u : A ≤ D) :
    ∃ C, ∀ {g₂ : ℝ} {k : ℤ} {P : Period → ℝ}, Candidate g₂ k P → 0 < g₂ →
      (Test P r A D C ↔ Stable (Stress.rect P) r) := by
  obtain ⟨C,h⟩ := criterion q o u
  exact ⟨C,fun j i => ⟨h j i,fun w => necessary i j w o u C⟩⟩

theorem iff_rank (q : 0 < r) (o : 1 < A) (u : A ≤ D) (j : Candidate g₂ k P)
    (i : 0 < g₂) :
    (∀ C, Test P r A D C) ↔ Stable (Stress.rect P) r :=
  ⟨unbounded q o u j i,fun w => necessary i j w o u⟩

theorem scalar (q : 0 < r) (o : 1 < A) (u : A ≤ D) (j : Candidate 1 l P) :
    (∀ C, Test P r A D C) ↔ ThermalBound.Scalar l r :=
  (iff_rank q o u j one_pos).trans (AlongTime.Window.standard_iff j)

theorem obstruction (q : 0 < r) (o : 1 < A) (u : A ≤ D) (j : Candidate g₂ k P)
    (i : 0 < g₂) (v : ¬Stable (Stress.rect P) r) :
    ∃ C, ∀ R > 0, ∀ x y, Fits A D x y → ∀ a b, 0 < a → a < b → b ≤ 1 →
      ∀ X, HeatList (fun t => box P R t x y) X → ∀ M, thermal X 1 r ≤ exp (-M) →
      M < renyi (fun t => box P R t x y) a b + C/(1-a) := by
  obtain ⟨C,h⟩ := criterion q o u
  refine ⟨C,?_⟩
  intro R p x y m a b k l d X w M g
  have f : surplus (fun t => box P R t x y) a b M < C :=
    lt_of_not_ge (fun r => v (h j i ⟨R,x,y,a,b,M,X,p,m,k,l,d,w,g,r⟩))
  rw [add_comm,← sub_lt_iff_lt_add,lt_div_iff₀ (sub_pos.mpr (l.trans_le d)),mul_comm]
  exact f

#print axioms exact_criterion
#print axioms iff_rank
#print axioms scalar
#print axioms obstruction

end YMCS.Five.Exterior.OneSquare.Rectangle
