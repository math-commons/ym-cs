import SignedFiveOffset
/-! A joint signed bound for marks distributed across the physical torus. -/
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

def cellTest (n i : ℕ) (f : Probe) (_ : ℕ) (v : ℝ) :=
  Spends (radius n) i (radius n + 1) v f

def jointBound (β : ℝ) (k : ℤ) (n i : ℕ) (N : Shape) (B : ℝ) :=
  ∀ (f : Probe) (v : ℝ), 0 < n → laid (radius n) i N (cellTest n i) f n v →
    readout β k N f ≤ Real.exp (n*B - β*v/16)

lemma cell_bound (p : 0 < β) (k : ℤ) (h : 0 < i)
    (q : tiltedCube β C (4*(n+1)*i) (Torus.gauge β)) (w : Real.log β ≤ (i:ℝ)^3)
    (l : 0 < m) (e : cellTest n i f m v) (a : 0 ≤ C) :
    readout β k (board (radius n) i) (fill (radius n) i f) ≤
      Real.exp (((2*i:ℕ):ℝ)^3 * ((-β/16)*v + m*overhead k n C)) := by
  refine (cost_terminal p.le k h q w le_rfl e).trans (Real.exp_le_exp.mpr ?_)
  have z : 0 < overhead k n C := overhead_pos k n a
  have b : (1:ℝ) ≤ m := by exact_mod_cast l
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right b z.le]

theorem joint_grid (k : ℤ) (h : L ∈ sizes) (a : 0 < δ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      jointBound (beta 1 o.a) k n (blocks δ o) o.sides B := by
  obtain ⟨C,D,E,c,d,e,v⟩ := costs_finite k (radius n) a h
  obtain ⟨H,l,y⟩ := cube_tilts 0
  have b := overhead_pos k n l
  refine ⟨overhead k n H+E+D+C,by positivity,?_⟩
  filter_upwards [v,log_fit (r:=id) (spacing L) a,
    (large_beta (r:=id) (spacing L)).eventually y] with o q j w f t u z
  have g := blocks_pos δ o
  refine (on_grid (B:=-(beta 1 o.a)/16) (H:=overhead k n H) q c d e u z
    (fun _ _ _ b x => cell_bound (beta_pos o) k g (w _ (by positivity)).1 j b x l)).trans_eq ?_
  congr 1
  ring

end YMCS.Marked.Shell.LocalPhase
end
