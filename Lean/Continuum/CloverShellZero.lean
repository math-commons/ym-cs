import CloverShellRoute
/-! For any two zero-mass tile densities an explicit continuous signed kernel realizes both marginals without division. -/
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
variable {ι : Type*} {l₀ : Filter ι} {A : ι → Tiles n → ℂ} {e : Tiles n → ℝ}

def neutral (P : Tiles n → ℂ) := (∫ W, P W ∂white n) = 0

lemma neutral_first (k : ℤ) (r : Mesh 1) : neutral (firstLaw k r) := first_mass k r

lemma neutral_nth (m : 2 ≤ n) (k : ℤ) (o : Observation 1 n) : neutral (nthLaw k o) := by
  have q := omitted (l:=⟨0,by omega⟩) k o (Q:=fun _ => 1) continuous_const (fun _ _ => rfl)
  simpa only [neutral,mul_one] using q

def basic (P D : Tiles n → ℂ) (s : Tiles n × Tiles n) := P s.1 + D s.2

lemma basic_cont {D : Tiles n → ℂ} (b : Continuous P) (d : Continuous D) :
    Continuous (basic P D) := (b.comp continuous_fst).add (d.comp continuous_snd)

lemma basic_source {D : Tiles n → ℂ} (P : Tiles n → ℂ) (d : Continuous D) (t : neutral D) :
    source (basic P D) = P := by
  funext U
  unfold neutral at t
  simp only [source,basic,integral_add (integrable_const _) (white_int d),t,integral_const,probReal_univ,
    one_smul,add_zero]

lemma basic_dest (D : Tiles n → ℂ) (b : Continuous P) (t : neutral P) :
    dest (basic P D) = D := by
  funext V
  unfold neutral at t
  simp only [dest,basic,integral_add (white_int b) (integrable_const _),t,integral_const,
    probReal_univ,one_smul,zero_add]

end YMCS.Marked.Shell
end
