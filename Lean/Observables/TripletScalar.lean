import TripletTest
import ElementaryScore

/-!
# The three-trace certificate at a fixed aspect ratio characterizes the scalar input
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}

theorem standard_iff (a : Candidate 1 l P) :
    Stable (Stress.rect P) r ↔ ThermalBound.Scalar l r := by
  constructor
  · rintro ⟨z,d,q,j,v⟩
    obtain ⟨m,f⟩ := Stress.relative_data a
    obtain ⟨μ,p,w⟩ := (relative_uniform v 1).fast q m.trace
    exact ⟨_,_,_,_,f,q,j,p,w⟩
  rintro ⟨Q,z,d,μ,f,q,j,p,w⟩
  exact ⟨_,d,q,j,profile_uniform a f (Cylinder.uniform_log w q p)⟩

theorem Budget.iff_scalar (b : Budget r (ratio j) τ N) (s : 0 < S) (q : 0 < r) (l : ℕ) :
    (∃ L, 0 < L ∧ Pass 1 l S L r j) ↔ ThermalBound.Scalar l r := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (b.iff_rank one_pos a s q).trans (standard_iff a)

theorem fixed_aspect (q : 0 < r) :
    ∀ᶠ j in atTop, ∀ l : ℕ, ∀ S : ℝ, 0 < S →
      ((∃ L, 0 < L ∧ Pass 1 l S L r j) ↔ ThermalBound.Scalar l r) := by
  obtain ⟨_,_,v⟩ := budgets r
  exact v.mono fun _ b l _ s => b.iff_scalar s q l

theorem Budget.plane (b : Budget r (ratio j) τ N) (s : 0 < S) (q : 0 < r)
    (u : 0 < L) (h : Pass 1 l S L r j) :
    Separated l ∧ (Survives l ↔ 0 < Elementary.score l) := by
  have v := (b.iff_scalar s q l).mp ⟨L,u,h⟩
  exact ⟨scalar_gap v,Elementary.three_iff v⟩

#print axioms standard_iff
#print axioms Budget.iff_scalar
#print axioms fixed_aspect
#print axioms Budget.plane

end YMCS.Five.Exterior.Slab.AlongTime.Window
