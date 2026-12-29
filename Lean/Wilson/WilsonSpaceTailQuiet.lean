import WilsonSpaceTailLift
/-!
# Tightness implies uniform near-origin regularity on the physical torus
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

variable {P : ∀ i, Plane.Base (N i) → ℂ} (v : BoundedPower P)


def Quiet (N : ℕ → Shape) (P : ∀ i, Plane.Base (N i) → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 (0:Area),
    ∀ᶠ i in atTop, ∀ y : Plane.Base (N i), chart (N i) y ∈ V → loss (P i) y ≤ ε

lemma short_axes {N : Shape} {δ γ : ℝ} {x : Plane.Base N}
    (h : chart N x ∈ arc δ ×ˢ arc γ) :
    ∃ m n : ℤ, x = offset N m n ∧ |(m:ℝ)| ≤ δ * (N 0).val ∧ |(n:ℝ)| ≤ γ * (N 1).val := by
  obtain ⟨a,b⟩ := h
  obtain ⟨m,c,d⟩ := short_axis (x:=x.1) a
  obtain ⟨n,e,f⟩ := short_axis (x:=x.2) b
  exact ⟨m,n,by ext <;> simp [offset,c,e],d,f⟩

include v in
theorem tight_quiet (h : spatialTight N P) : Quiet N P := by
  intro ε e
  obtain ⟨δ,d,u₀⟩ := h.1.control v (fun i => Nat.cast_pos.mpr (N i 0).pos) (half_pos e)
  obtain ⟨γ,j,u₁⟩ := h.2.control v (fun i => Nat.cast_pos.mpr (N i 1).pos) (half_pos e)
  refine ⟨_,prod_mem_nhds (arc_nhds d) (arc_nhds j),?_⟩
  filter_upwards [u₀,u₁,v.pos] with i a b c
  intro y h₀
  obtain ⟨m,n,rfl,l,r⟩ := short_axes h₀
  exact (loss_bounds c _).2.trans ((mileage_add c _ _).trans
    ((add_le_add (a m l) (b n r)).trans_eq (add_halves _)))

#print axioms Quiet
#print axioms short_axes
#print axioms tight_quiet
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
