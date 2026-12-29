import SignedFiveFit
/-! The terminal comparison width is independent of the number of marked factors. -/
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
variable {A : Fin n → Field N → ℂ}
variable {b : ℕ}

def jointAt (r : ℕ) (β : ℝ) (k : ℤ) (n i : ℕ) (N : Shape) (B : ℝ) :=
  ∀ (f : Probe) (v : ℝ), 0 < n → laid (radius r) i N (cellTest r i) f n v →
    readout β k N f ≤ Real.exp (n*B - β*v/16)

theorem spread_grid (k : ℤ) (h : L ∈ sizes) (a : 0 < δ) (r n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      jointAt r (beta 1 o.a) k n (blocks δ o) o.sides B := by
  obtain ⟨C,D,E,c,d,e,v⟩ := costs_finite k (radius r) a h
  obtain ⟨H,l,y⟩ := cube_tilts 0
  have b := overhead_pos k r l
  refine ⟨overhead k r H+E+D+C,by positivity,?_⟩
  filter_upwards [v,log_fit (r:=id) (spacing L) a,
    (large_beta (r:=id) (spacing L)).eventually y] with o q j w f t u z
  have g := blocks_pos δ o
  refine (on_grid (B:=-(beta 1 o.a)/16) (H:=overhead k r H) q c d e u z
    (fun _ _ _ b x => cell_bound (beta_pos o) k g (w _ (by positivity)).1 j b x l)).trans_eq ?_
  congr 1
  ring


end YMCS.Marked.Shell.LocalPhase
end
