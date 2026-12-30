import WOffsetKernel
/-! A common fixed-level, fixed-period subsequence for tested windows and separated sharp squares. -/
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

def Family (M : ℕ → Shape) (b₀ : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (θ : ℝ) (w : ℕ → ℝ) : Prop :=
  ∃ (R : Responses) (W : ℕ → ℕ → ℝ → ℂ) (C : ℕ → ℕ → Date × Area → ℂ),
    RefinesSpace M ∧ TorusLimit M b₀ k L θ R ∧
    Records M b₀ k (sidesWithPoint L) (weightsWithPoint M) W ∧
    ∀ p q : ℕ, Response M b₀ k L p q (w p/10) (w q/10) (C p q)

theorem separated_windows (k : ℕ) :
    ∃ l : ℕ+, Odd l.val ∧ 32 ≤ l.val ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ (h : ℕ+) (r : ℝ), 0 < r ∧
      ∀ z : ℝ, 0 < z → z ≤ r → ∀ w : ℕ → ℝ, (∀ p, w p ∈ Set.Ioc (0:ℝ) t) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Family (lattice l (Profile.cube h) ∘ φ) (levelβ l (10*h.val/z) ∘ φ) k
            (probeLengths l h.val w ∘ φ) θ w := by
  obtain ⟨l,o,e,t,a,b,x⟩ := sharp_windows k
  refine ⟨l,o,e,t,a,b,?_⟩
  intro θ p q
  obtain ⟨h,r,u,d⟩ := x θ p q
  refine ⟨h,r,u,?_⟩
  intro z y f w v
  obtain ⟨φ,R,W,s,m,A,H⟩ := d z y f w v
  obtain ⟨E,i,j,c,g,B⟩ := A.space
  obtain ⟨D,i',j',c',g',Z,_⟩ := A.tests.with_point.reconstruct q H
  exact ⟨φ,s,R,W,fun p q x => smoothPart A B m H Z p q x.1 x.1 x.2,m,A,H,
    fun i j => response_kernel A B m H Z (cube_setting (by omega) s b v A q i j)⟩

#print axioms separated_windows

end YMCS.Torus.WilsonLoop.Time.Separation
