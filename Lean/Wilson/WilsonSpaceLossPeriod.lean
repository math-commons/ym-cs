import WilsonSpaceLossIdentity
/-!
# Fixed-level schedule with joint sharp and averaged families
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


theorem sharp_windows (k : ℕ) :
    ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ (h : ℕ+) (r : ℝ), 0 < r ∧
      ∀ z : ℝ, 0 < z → z ≤ r → ∀ w : ℕ → ℝ, (∀ p, w p ∈ Set.Ioc (0:ℝ) t) →
        ∃ (φ : ℕ → ℕ) (R : Responses) (W : ℕ → ℕ → ℝ → ℂ), StrictMono φ ∧ RefinesSpace (lattice l (cube h) ∘ φ) ∧
          TorusLimit (lattice l (cube h) ∘ φ) (levelβ l (10*h.val/z) ∘ φ) k
            (probeLengths l h.val w ∘ φ) θ R ∧
          Records (lattice l (cube h) ∘ φ) (levelβ l (10*h.val/z) ∘ φ) k
            (sidesWithPoint (probeLengths l h.val w ∘ φ))
            (weightsWithPoint (lattice l (cube h) ∘ φ)) W := by
  obtain ⟨l,o,e,t,b,c,p⟩ := fixed_level k
  refine ⟨l,o,e,t,b,c,?_⟩
  intro θ v y
  obtain ⟨h,r,q,d⟩ := p θ v y
  refine ⟨h,r,q,?_⟩
  intro z u a w m
  have g : Aperture (lattice l (cube h)) (levelβ l (10*h.val/z)) k
      (probeLengths l h.val w) θ := fun i => (d z u a).fixed (m i)
  obtain ⟨φ,R,W,x,t₀,w₀⟩ := joint_choice g
  have B (j : Axis) : Tendsto (fun i => (lattice l (cube h) (φ i) j).val) atTop atTop := by
    refine ((span_grows (l:=l) (by omega) (cube h)).comp x.tendsto_atTop).congr ?_
    intro i
    simp only [Function.comp_apply,span,lattice_length,cube_length]
  exact ⟨φ,R,W,x,refines_space (N:=lattice l (cube h) ∘ φ) (B 0) (B 1),t₀,w₀⟩


#print axioms sharp_windows
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
