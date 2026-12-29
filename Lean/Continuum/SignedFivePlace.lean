import SignedFiveSpoke
/-! All positions may vary, coincide or cross a periodic seam. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}

theorem spoke_bound (q : jointBound β k n i N B) (w : 0 < n) (x : Fin n → Site N)
    (e : ∀ d, (n+1)*reserve n i ≤ (N d).val) (l : ∀ j, 0 ≤ t j)
    (b : ∀ j d, block 7 d (s j))
    (a : ∀ j, Spends (radius n) i 6 (t j) (s j)) :
    ‖expectation β k (spoke x s)‖ ≤ Real.exp (n*B - β*((∑ j, t j)/n)/16) := by
  obtain ⟨z,y,o,g⟩ := aligned_exists x e
  let u (j : Fin n) := carried (o j) (s j)
  have h (j : Fin n) (d : Axis) : block (radius n) d (u j) := by
    apply carry_block (b j d)
    have := (g j d).2.1
    have := exact_width n
    omega
  have p (j : Fin n) : Spends (radius n) i (radius n+1) (t j) (u j) := by
    apply shifted_bill (a j)
    intro d
    have := (g j d).2.1
    have := exact_width n
    omega
  have e₀ := grid_group N (v:=y) (r:=radius n) (i:=i) (u:=u)
    (P:=cellTest n i) (z:=fun j => t j/n) w
    (fun j d => by rw [exact_width]; exact (g j d).2.2) h
    (fun _ b₀ => group_bill w b₀ l p)
  have d : spoke (fun j => x j+(z+pivot N)) s =
      Unpaired.sample N (together univ (distribute (radius n) y u)) :=
    funext fun U => (positioned g (exact_width n) s U).symm
  rw [← spoke_shift β k x s (z+pivot N),d]
  rw [← sum_div] at e₀
  exact q _ _ w e₀

end YMCS.Marked.Shell.LocalPhase
end
