import CloverShellTailPlain
/-! Quantitative estimates use the complete physical insertions. The site assignment and each label can change along the approach. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}

abbrev Reading := (q : Mesh 1) → (Field q.sides → ℂ) → ℂ

def Resolves (Q : ι → Mesh 1) (G : Filter ι) (k : ℤ) (H : Reading) :=
  ∀ (T : ∀ i, Field (Q i).sides → ℂ), (∀ i, Continuous (T i)) →
    ∀ (b : ℕ) (K : ℝ), 0 < K → (∀ᶠ i in G, ∀ U, (Q i).a^b * ‖T i U‖ ≤ K) →
    (∀ᶠ i in G, (Q i).a^b * ‖expectation (beta 1 (Q i).a) k (T i)‖ ≤ 1) →
    Rapid Q G (fun i => expectation (beta 1 (Q i).a) k (T i) - H (Q i) (T i))

def PhysicalRate (Q : ι → Mesh 1) (G : Filter ι) (k : ℤ) (H : Reading) :=
  Rapid Q G (fun i => (firstReal k (Q i) : ℂ) - H (Q i) (diagonalMark k (Q i))) ∧
  ∀ n : ℕ, 0 < n → ∀ (P : ι → Fin n → Label) (y : ∀ i, Fin n → Site (Q i).sides)
    (v : ι → Fin n → Axis → ℤ), Rapid Q G (fun i =>
      localRead k (P i) ⟨Q i,y i,v i⟩ - H (Q i) (productMark k (Q i) (P i) (y i)))

theorem Resolves.physical {H : Reading} (u : Resolves Q G k H)
    (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L)) : PhysicalRate Q G k H := by
  have b := x.eventually (global_marks k w)
  have v (m : ℕ) (h : 0 < m) :=
    old_means k w h (R₂:=Q) x (Eventually.of_forall fun _ => le_rfl)
  constructor
  · have g := u (fun i => diagonalMark k (Q i)) (fun _ => diagonal_cont _ _) 4 17
      (by norm_num) (b.mono fun _ t => t.1)
      (by simp only [diagonal_read]; exact (v 1 one_pos).mono fun _ t => t.1)
    simp only [diagonal_read] at g
    exact g
  intro n h P y z
  exact u (fun i => productMark k (Q i) (P i) (y i)) (fun _ => product_cont _ _ _ _)
    (4*n) (17^n) (by positivity) (b.mono fun i t => t.2 n (P i) (y i))
    ((v n h).mono fun i t => t.2 (P i) ⟨Q i,y i,z i⟩ rfl)

end MarkFlow

end YMCS.Marked.Shell
end
