import AxialBudget
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold
variable {w : ℕ → ℝ} {x : Site M} {f : Field M → ℂ}

variable {B H C : ℝ} {Y : Laws M}

def scaled (Y : Laws M) (B : ℝ) (V : Field M) : ℂ := ↑(B * (Y.loss V-Y.loss 1))

theorem rotate_loss (k : Y.Regular) (g : Frames M) (V : Field M) :
    Y.loss (rotate g V) = Y.loss V := by
  have a := Complex.ofReal_injective (k.e.inv g V)
  have b := Complex.ofReal_injective (k.p.inv g V)
  simp only [Laws.loss,k.a.inv g V,a,b]

theorem LocalSum.centered (e : LocalSum (scaled Y B) r C R w) (k : Y.Regular)
    (z : ∀ V, Y.a V ≠ 0 → ∃ g, Small r (rotate g V)) (m : count M*(w R*r^2) ≤ H) :
    Centered Y B C H := by
  intro V h
  obtain ⟨g,j⟩ := z V h.1
  have q := e.estimate j
  rw [scaled,rotate_loss k,energy_rotated,Complex.norm_real,Real.norm_eq_abs] at q
  exact q.trans (add_le_add_right m _)

/-- The hypothesis on the signed support follows for a saturated chart,
with no need to parametrize gauge orbit stabilizers. -/
theorem supported {l : ℕ+} {Q : Set (Field M)} {P : Window.Sweep l M} {s : ℝ}
    (a : Window.Chart Q δ P) (h : ∀ V ∈ Q, Small r V) (hs : 0 ≤ s)
    (J : Laws (Cells.fine l M)) (V : Field M) (u : (J.out a.window.cut hs).a V ≠ 0) :
    ∃ g, Small r (rotate g V) := by
  by_contra! z
  apply u
  change a.window.cut.applyK s J.a V = 0
  unfold Cut.applyK
  suffices ∀ U, a.window.cut.accept U V = 0 by simp [Cut.K,this]
  intro U
  simp only [Window.cut,Set.indicator]
  split
  next v =>
    obtain ⟨g,_,⟨⟨V₀,X⟩,⟨m,_⟩,rfl⟩,e⟩ := (Window.orbit_iff _).mp v
    have b : rotate g V₀ = V := congrArg Prod.snd e
    have t : rotate g⁻¹ V = V₀ := by
      rw [← b]
      funext i
      simp [rotate,mul_assoc]
    exact (z g⁻¹ (t.symm ▸ h V₀ m)).elim
  · rfl
end Fold

end
end YMCS.Torus.Vacuum.Forest
