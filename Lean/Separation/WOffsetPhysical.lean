import WOffsetCompact
import WilsonSpaceLossPeriod
/-! Verification of the spatial fractions on the original small-cube schedule. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

variable {l h : ℕ+} {t : ℝ} {φ : ℕ → ℕ} {w : ℕ → ℝ}

lemma side_fraction (d : 2 ≤ l.val) (h : ℕ+) {s : ℝ} (v : 0 < s) (e : StrictMono φ) :
    Tendsto (fun i => (side l h.val s (φ i):ℝ) / span (lattice l (Profile.cube h) ∘ φ) i)
      atTop (𝓝 (s/10)) := by
  refine (((Profile.ratio_limit d h.pos v).div_const 10).comp e.tendsto_atTop).congr fun i => ?_
  simp only [Function.comp_apply,Profile.span,lattice_length,Profile.cube_length,sideRatio]
  push_cast
  ring

theorem cube_setting (d : 2 ≤ l.val) (e : StrictMono φ) (f : t ≤ 1)
    (v : ∀ p, w p ∈ Set.Ioc (0:ℝ) t)
    {R : Responses} (A : TorusLimit (lattice l (Profile.cube h) ∘ φ) b₀ k
      (probeLengths l h.val w ∘ φ) θ R) (lt : θ < 1) (p q : ℕ) :
    Setting (lattice l (Profile.cube h) ∘ φ) b₀ k (fun i => (probeLengths l h.val w ∘ φ) i p)
      (fun i => (probeLengths l h.val w ∘ φ) i q) θ (w p/10) (w q/10) := by
  have b (i : ℕ) : w i / 10 ∈ Set.Ico (0:ℝ) (1/2) :=
    ⟨by linarith [(v i).1],by linarith [(v i).2]⟩
  refine ⟨?_,A.tests p,A.tests q,lt,side_fraction d h (v p).1 e,side_fraction d h (v q).1 e,
    b p,b q⟩
  intro i j
  simp only [Function.comp_apply,lattice_length,Profile.cube_length]

#print axioms cube_setting

end YMCS.Torus.WilsonLoop.Time.Separation
