import CloverShellSmoothCompare
/-! A reference-free formulation comparing two rectangles on the same regular sublattice. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable (S A E U V W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

def AlignedCounts (m : ℕ) (b : Axis → ℕ) :=
  (∀ q, ∃ t, S.len q = b 2 + m*t) ∧ (∀ q, ∃ t, A.len q = b 0 + m*t) ∧
  (∀ q, ∃ t, E.len q = b 1 + m*t)

def pairValue (l : ℕ) (q : Mesh 1) :=
  (armMean S A E l (diag 0) q - armMean U V W l (diag 0) q)/(q.a:ℂ)^3

lemma pair_eq (l : ℕ) :
    pairValue S A E U V W l = armResponse S A E l (diag 0) - armResponse U V W l (diag 0) := by
  funext q
  simp only [pairValue,Pi.sub_apply,armResponse,responseAt,← sub_div,sub_sub_sub_cancel_right]
  rfl

def PairEstimate (l m : ℕ) (b : Axis → ℕ) :=
  ∀ L ∈ sizes, ∃ z : ℝ, ∀ S A E U V W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L),
    rect_size S A E = L → rect_size U V W = (fun _ => 1) →
    AlignedCounts S A E m b → AlignedCounts U V W m b →
    Tendsto (pairValue S A E U V W l) (approach thermalNode L) (𝓝 (z:ℂ))

theorem pair_necessary {l : ℕ} (m : ℕ) (b : Axis → ℕ) (h : FirstEstimate l) :
    PairEstimate l m b := by
  intro L w
  obtain ⟨z,v⟩ := h L w
  obtain ⟨y,t⟩ := h (fun _ => 1) (fun _ => one_pos)
  refine ⟨z-y,?_⟩
  intro S A E U V W a c _ _
  have r := rect_limit S A E (spacing L)
  have u := rect_limit U V W (spacing L)
  rw [a] at r
  rw [c] at u
  rw [pair_eq,Complex.ofReal_sub]
  exact ((v.ofReal.comp r).congr (f₂:=armResponse S A E l (diag 0))
    (fun q => first_real l (rectangle S A E q))).sub
      ((t.ofReal.comp u).congr (fun q => first_real l (rectangle U V W q)))
end Unpaired

end YMCS.Marked.Shell
end
