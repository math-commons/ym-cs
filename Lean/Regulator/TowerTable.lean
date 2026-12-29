import TowerRatio
import TowerQuiet
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

variable {P : ℝ → Shape}

def tableOn (r : Recipe l τ k) (P : ℝ → Shape) (B F : ℝ) (n : ℕ) :=
  topTable r.setup (exampleLaw r.setup r.γ r.D F n (P B))

def onPair (r : Recipe l τ k) (P : ℝ → Shape) (t x y B F : ℝ) (n : ℕ) :=
  let M := atStop t x y F
  let z := tableOn r P B F n
  2*log ‖z M‖ - log ‖z (twiceTime M)‖

def Recipe.gridTest (r : Recipe l τ k) (R : ℝ) (P : ℝ → Shape) :=
  ∀ t x y, ShortTriple R t x y → QuietsByBand l (onPair r P t x y)

def Certified (r : Recipe l τ k) (P : ℝ → Shape) (R V b : ℝ) :=
  ∀ᶠ B : ℝ in atTop, ∀ F, B ≤ F → F < B*l.val → ∀ n,
    let Y := exampleLaw r.setup r.γ r.D F n (P B)
    ReadAt r.setup r.γ r.D (P B) F n Y ∧
    ∀ M, WindowSize R (V*fraction R) F M →
      ∃ s : Vacuum.Forest.Repeated.Rect M (P B), Consistent r.setup (topLog r.setup s Y) ∧
        Estimates r.setup r.γ r.D F n M (b*fraction R*F) (topCap r.setup s Y)

lemma grid_choice (h : SingleGrid r.setup r.γ r.D R V b) :
    ∃ P, Certified r P R V b := by
  obtain ⟨F₀,w⟩ := h
  choose P u using fun B : ℝ => w (B*l.val)
  refine ⟨P,?_⟩
  filter_upwards [eventually_ge_atTop F₀] with B d F g i n
  obtain ⟨t,e⟩ := u B F (d.trans g) i.le n
  have z : ReadAt r.setup r.γ r.D (P B) F n (exampleLaw r.setup r.γ r.D F n (P B)) := by
    rw [exampleLaw,dif_pos t]
    exact t.choose_spec
  exact ⟨z,fun M m => ⟨(e M m).1,(e M m).2 _ z⟩⟩

end
end YMCS.Torus.ObservationGrid
