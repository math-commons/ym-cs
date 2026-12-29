import RepeatCover
import RepeatRate
import TileLinkRadius
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

def Double.copy (b : Double M N) (U : Field M) : Field N :=
  fun i => U (b.project i.1,i.2)

lemma Double.sheets (b : Double M N) (U : Field M) : Sheets U (b.copy U) := by
  obtain ⟨p,h⟩ := b.equiv
  refine ⟨p,fun y z i => ?_⟩
  simp only [Double.copy,b.moves,h]

def Circle (b : Double M N) (δ : ℝ) (U : Field M) (V : Field N) :=
  ∃ (a : Space M) (g : Frames M) (q : Frames N), ‖a‖ ≤ δ ∧
    U = rotate g (lift a) ∧ V = rotate q (b.copy (lift a))

lemma center (b : Double M N) (p : 0 ≤ ε) : Circle b ε 1 1 := by
  refine ⟨0,1,1,by simpa using p,?_,?_⟩ <;> funext i <;>
    simp [lift_zero,rotate,Double.copy]

lemma Double.more (b : Double M N) (h : Tall m M) : Tall m N := by
  intro i
  rw [b i]
  have := h i
  split <;> omega

variable {b₀ : Double M N} {μ : ℝ}

theorem initial (z : Circle b₀ ε U V) (h : Tall m M) (e₁ : 4 ≤ m)
    (hε : Squares.linkPrice * ε ≤ width) (k : ℤ) (β : ℝ) :
    log (gauge β U) - log (gauge β V) / 2 = 0 ∧
    |log (paired β k U) - log (paired β k V) / 2| ≤
      bill k * count M * exp (-decayRate*m) := by
  obtain ⟨a,g,q,t,rfl,rfl⟩ := z
  have j : Close width (lift a) := fun i => (Squares.radius t i).trans hε
  have d₀ := b₀.sheets (lift a)
  constructor
  · rw [gauge,gauge,Real.log_exp,Real.log_exp,energy_rotated,energy_rotated,d₀.cost]
    ring
  · have p : Close width (b₀.copy (lift a)) := fun i => j (b₀.project i.1,i.2)
    simpa only [Torus.paired,gauge,energy_rotated,determinant_rotated] using
      d₀.paired h (b₀.more h) e₁ j p k β

end Repeated

end
end YMCS.Torus.Vacuum.Forest
