import WilsonSpaceTorusShift
/-!
# Convergence of independently moving tests and exact joint translation on the lattice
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


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)


theorem tested_slide (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (p q : ℕ) (f g : Window) (i : ℕ) (t : ℤ) (v : Plane.Base (N i)) :
    tested N b k L p q (shifted (chart _ v) f) (shifted (chart _ v) g) i t =
      tested N b k L p q f g i t := by
  rw [tested,tested,stencil,stencil]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ ?_
  intro x
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ ?_
  intro y
  have l (x : Plane.Base (N i)) : (Equiv.addRight v) x = x + v := rfl
  simp only [l,sampled_shift,plate,move_across]

include u

theorem TorusLimit.poles (p q : ℕ) {f g : Window} {v w : ℕ → Window}
    (a : Tendsto v atTop (𝓝 f)) (c : Tendsto w atTop (𝓝 g))
    (e : t ∈ Set.Ioo (0:ℝ) 1) (r : Near (span N) atTop x t) :
    Tendsto (fun i => tested N b k L p q (v i) (w i) i (x i))
      atTop (𝓝 (R p q f g t)) := by
  let A (n : ℕ) := if n = 0 then p else q
  let V (i n : ℕ) := sample (N i) (if n = 0 then v i else w i)
  have d : Tracks N (fun i => V i 0) f := Tracks.exact a
  have z : Tracks N (fun i => V i 1) g := Tracks.exact c
  exact (u.labels A).moving (F:=V) 0 1 d z e r

#print axioms tested_slide
#print axioms TorusLimit.poles
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
