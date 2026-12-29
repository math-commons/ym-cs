import CloverResponseRibbon
/-! Periodic site geometry in fractions of the actual rectangular periods. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}

def posn (x : Site N) (i : Axis) : ℝ := (x i).val / ((N i).val:ℝ)

def Near (ρ : ℝ) (x y : Site N) :=
  ∀ i, ∃ a : ℤ, |posn y i - posn x i - a| ≤ ρ

def Region (ρ : ℝ) (x : Site N) := {y | Near ρ x y}

lemma self_near (p : 0 ≤ ρ) (x : Site N) : Near ρ x x :=
  fun _ => ⟨0,by simpa using p⟩

lemma reverse (a : Near ρ x y) : Near ρ y x := by
  intro i
  obtain ⟨m,b⟩ := a i
  refine ⟨-m,?_⟩
  rw [Int.cast_neg,show posn x i - posn y i - -↑m = -(posn y i - posn x i - ↑m) by ring,abs_neg]
  exact b

lemma enlarge (a : Near ρ x y) (b : ρ ≤ σ) : Near σ x y := by
  intro i
  obtain ⟨m,d⟩ := a i
  exact ⟨m,d.trans b⟩

lemma concatenate (a : Near ρ x y) (b : Near σ y z) : Near (ρ+σ) x z := by
  intro i
  obtain ⟨m,d⟩ := a i
  obtain ⟨q,e⟩ := b i
  refine ⟨m+q,?_⟩
  rw [Int.cast_add,show posn z i - posn x i - (↑m+↑q) =
    (posn y i - posn x i - ↑m) + (posn z i - posn y i - ↑q) by ring]
  exact (abs_add_le _ _).trans (add_le_add d e)

end YMCS.Marked.Replicas
end
