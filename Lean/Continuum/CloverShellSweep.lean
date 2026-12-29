import CloverShellSlot
/-! Iterated centering as a single density independent of the choice of labels. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}

def sweep (μ : Fin n → Tiles 1 → ℂ) (P : Tiles n → ℂ) : List (Fin n) → Tiles n → ℂ
  | [] => P
  | i :: s => centerSlot i (μ i) (sweep μ P s)

def centeredTest (μ G : Fin n → Tiles 1 → ℂ) (s : List (Fin n)) (i : Fin n) (V : Tiles 1) :=
  if i ∈ s then G i V - moment (μ i) (G i) else G i V

lemma sweep_cont (b : ∀ i, Continuous (μ i)) (h : Continuous P) (s : List (Fin n)) :
    Continuous (sweep μ P s) := by
  induction s with
  | nil => exact h
  | cons i s ih => exact center_cont i (b i) ih

lemma centered_cons (μ G : Fin n → Tiles 1 → ℂ) (i : Fin n) {s : List (Fin n)}
    (e : i ∉ s) :
    centeredTest μ (adjust i (μ i) G) s = centeredTest μ G (i :: s) := by
  funext j V
  by_cases y : j = i
  · subst j
    simp [centeredTest,adjust,e]
  have v : adjust i (μ i) G j = G j := by funext W; exact if_neg y
  simp [centeredTest,v,y]

theorem sweep_test (b : ∀ i, Continuous (μ i)) (h : Continuous P) (d : ∀ j, Continuous (G j))
    {s : List (Fin n)} (e : s.Nodup) :
    (∫ W, sweep μ P s W * test G W ∂white n) =
      ∫ W, P W * test (centeredTest μ G s) W ∂white n := by
  induction s generalizing G with
  | nil =>
    have t : centeredTest μ G [] = G := by funext i V; simp [centeredTest]
    rw [sweep,t]
  | cons i s ih =>
    obtain ⟨a,t⟩ := List.nodup_cons.mp e
    rw [sweep,slot_test i (b i) (sweep_cont b h s) d,ih (adjust_cont i _ d) t,
      centered_cons _ _ i a]

end YMCS.Marked.Shell
end
