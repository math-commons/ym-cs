import ThreeMassScan

/-!
# Reflected products and their ordinary means
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

lemma mirror_mean (l : ℕ) (y : StateWord) :
    kernel l empty y = InfiniteBox.sign y.data * plane l (reflect y.data) := by
  rw [kernel,gram]
  congr 1
  refine reorder l (pair_inj empty.upper y.upper) (reflect_inj y.upper.1)
    (finCongr (zero_add y.count)) ?_ ?_
  · intro j
    induction j using Fin.addCases
    · exact Fin.elim0 ‹Fin 0›
    simp [pair,reflect,empty]; rfl
  intro j
  induction j using Fin.addCases
  · exact Fin.elim0 ‹Fin 0›
  simp [pair,reflect,empty]; rfl

lemma mirror_id (D : Plan n) : reflect (reflect D) = D :=
  congrArg (Plan.mk _) (funext fun j => funext (mirror_twice (D.pos j)))

lemma clock_flat (t : ℝ) : flat (clock t) = 0 := by
  ext k
  by_cases h : k = 2 <;> simp [flat,clock,h]

lemma join_time (l : ℕ) (B : ℝ) (b : Upper (move P B)) (c : Upper (reflect (move D (-B))))
    (t : ℝ) (e : 2*B ≤ t) :
    let x : StateWord := ⟨_,_,b⟩
    let y : StateWord := ⟨_,_,c⟩
    InfiniteBox.sign y.data * corr l P D (clock t) =
      kernel l (advance x (t-2*B).toNNReal) y := by
  dsimp only [kernel,gram,advance]
  rw [(joined_shift l _ B b c (show 2*B ≤ clock t 2 from e)).2,clock_two,
    clock_flat,Real.coe_toNNReal _ (sub_nonneg.mpr e)]
  simp [shift]

#print axioms mirror_mean
#print axioms mirror_id
#print axioms clock_flat
#print axioms join_time

end YMCS.Marked.InfiniteBox.Space
