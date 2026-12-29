import WilsonSpaceBlendProfiles
/-!
# Reflection positivity survives arbitrary spatial mixing and the joint limit
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}

variable (h : Palette N b k L F θ) {W : ℕ → ℕ → ℝ → ℂ}

variable (r : Records N b k L F W)

include h r

theorem Records.centered : JointPositive W := by
  intro A _ P z g
  let y := fun i a => slotAt (span N) (z a) i
  have m : ∀ᶠ i in atTop, ∀ a, 0 ≤ y i a ∧ y i a + y i a < (N i 2).val :=
    eventually_all.mpr fun a => (h.origin (P a)).prices.early (g a)
  have u : ∀ᶠ i in atTop, ∀ a,
      shapeMean (b i) k (boxSquare (N i) (L i (P a))).toContour ≠ 0 :=
    eventually_all.mpr fun a => (h.origin (P a)).legal.mono (fun _ v => v.2.2)
  refine Time.Grid.closed_form (f:=atTop)
    (A:=fun i a c => ink N b k L F (P a) (P c) i (y i a+y i c) - 1) ?_ ?_
  · filter_upwards [m,u,(h.origin 0).legal] with i s v f₀
    let X : A × Plane.Base (N i) → Spatial (N i) :=
      fun x => atPlace x.2 (L i (P x.1))
    have w := centered_joint (k:=k) f₀.1 f₀.2.1 X (fun x => y i x.1)
      (fun x => s x.1) (fun x => (placed_mean _ _).trans_ne (v x.1))
    have e := stencil_positive w (fun a => F i (P a))
    simp only [ink,add_sub_cancel_left]
    exact e
  intro a c
  have d : z a+z c ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨add_pos (g a).1 (g c).1,by linarith only [(g a).2,(g c).2]⟩
  exact (r (P a) (P c) _ d _
    (((h.origin 0).prices.samples _).plus ((h.origin 0).prices.samples _))).sub_const _

#print axioms Records.centered
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
