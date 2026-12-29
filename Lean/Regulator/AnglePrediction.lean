import SUExponential
import Occurrence

open Finset Filter
namespace YMCS.MeanSeries
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Torus YMCS.Torus.Vacuum
open scoped Classical
noncomputable section
variable {J : Type*} [AddCommMonoid J] {M : Shape} {l : ℕ+}

open Cells

variable {Γ : Type*}

def letter (i : Γ) (c : ℂ) : A (Γ →₀ ℕ) := atom (Finsupp.single i 1) c

def generator (f : Axis → Γ) (ρ : ℝ) : Two (A (Γ →₀ ℕ)) :=
  !![letter (f 0) (Complex.I * ρ), letter (f 1) ρ + letter (f 2) (Complex.I * ρ);
    -letter (f 1) ρ + letter (f 2) (Complex.I * ρ), -letter (f 0) (Complex.I * ρ)]

lemma gen_bound (f : Axis → Γ) {ρ : ℝ} (hr : 0 ≤ ρ) (i j) :
    ‖generator f ρ i j‖ ≤ 2 * ρ := by
  fin_cases i <;> fin_cases j <;>
    simp only [generator]
  · simp [letter,norm_atom,abs_of_nonneg hr]; linarith
  · exact (norm_add_le _ _).trans (by simp [letter,norm_atom,abs_of_nonneg hr,two_mul])
  · exact (norm_add_le _ _).trans (by simp [letter,norm_atom,abs_of_nonneg hr,two_mul])
  · simp [letter,norm_atom,abs_of_nonneg hr]; linarith

def unitPoint (x : Γ → ℝ) (hx : ∀ i, |x i| ≤ 1) : Value (Γ →₀ ℕ) :=
  Occurrence.character (fun i => x i) (by intro i; simpa using hx i)

lemma letter_eval (x : Γ → ℝ) (hx : ∀ i, |x i| ≤ 1) (i : Γ) (c : ℂ) :
    evaluate (unitPoint x hx) (letter i c) = (x i:ℂ) * c := by
  change test _ (atom _ _) = _
  rw [basis_eval,unitPoint,Occurrence.point]

lemma gen_eval (x : Γ → ℝ) (hx : ∀ i, |x i| ≤ 1) (f : Axis → Γ) (ρ : ℝ) :
    read (unitPoint x hx) (generator f ρ) = Vacuum.algebra (fun i => ρ * x (f i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator,read,Vacuum.algebra,letter_eval] <;> ring

/-- The genuine compact SU(2) prediction on a closed real cube is
represented by one absolutely summable series, independently of all
periods. The variables may be identified by an arbitrary map. -/
theorem angle_prediction (l : ℕ+) (M : Shape)
    (f : Site (fine l M) × Axis → Axis → Γ)
    {ρ : ℝ} (hr : 0 ≤ ρ) (hρ : l.val * ρ ≤ 1/6656) :
    ∃ B : Site M × Axis → Two (A (Γ →₀ ℕ)),
      (∀ e, Near (B e) (1040 * l.val * ρ)) ∧
      ∀ (x : Γ → ℝ) (hx : ∀ i, |x i| ≤ 1) e,
        read (unitPoint x hx) (B e) =
          (Vacuum.predict l M (linksOf (fun a i => ρ * x (f a i))) e).val := by
  let X := fun e => generator (f e) ρ
  have a : (1:ℝ) ≤ l.val := by exact_mod_cast l.property
  have b : 2*ρ ≤ 1/2 := by nlinarith
  have t := angles_near (X := X) (fun e => gen_bound (f e) hr) b
  obtain ⟨B,hB,k⟩ := predictor (l := l) (M := M) (by positivity) t (by linarith)
  refine ⟨B,fun e => (hB e).mono (by linarith),fun x hx => ?_⟩
  exact k _ _ (reads (fun e => gen_eval x hx (f e) ρ))

end
end YMCS.MeanSeries
