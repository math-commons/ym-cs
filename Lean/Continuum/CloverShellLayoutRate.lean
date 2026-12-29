import CloverShellLayoutTerminal
/-! Uniform signed product estimates at any fixed comparison width. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

def lit (β : ℝ) (n i : ℕ) (f : Probe) (m : ℕ) (t : ℝ) :=
  m = 1 ∧ Requires (radius n) i (t/(2*β)) f

def SpreadRate (β : ℝ) (k : ℤ) (n i : ℕ) (N : Shape) (B : ℝ) :=
  ∀ (f : Probe) (t : ℝ), 0 < n → laid (radius n) i N (lit β n i) f n t →
    readout β k N f ≤ Real.exp (n*B - t/32)

lemma spread_leaf (p : 0 < β) (k : ℤ) (h : 0 < i)
    (q : tiltedCube β C (4*(n+1)*i) (Torus.gauge β)) (w : Real.log β ≤ (i:ℝ)^3)
    (v : lit β n i f m t) :
    readout β k (board (radius n) i) (fill (radius n) i f) ≤
      Real.exp (((2*i:ℕ):ℝ)^3 * ((-1/32)*t + m*overhead k n C)) := by
  obtain ⟨rfl,g⟩ := v
  refine (terminal_wide p.le k h q w g).trans_eq ?_
  rw [show β*(t/(2*β))/16 = t/32 by field_simp; ring]
  push_cast
  congr 1
  ring

theorem spread_hot (k : ℤ) (h : L ∈ sizes) (a : 0 < δ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      SpreadRate (beta 1 o.a) k n (blocks δ o) o.sides B := by
  obtain ⟨C,D,E,c,d,e,v⟩ := costs_finite k (radius n) a h
  obtain ⟨H,l,y⟩ := cube_tilts 0
  have b := overhead_pos k n l
  refine ⟨overhead k n H+E+D+C,by positivity,?_⟩
  filter_upwards [v,log_fit (r:=id) (spacing L) a,
    (large_beta (r:=id) (spacing L)).eventually y] with o q j w f t u z
  have g := blocks_pos δ o
  refine (on_grid (B:=-1/32) (H:=overhead k n H) q c d e u z
    (fun _ _ _ _ x => spread_leaf (beta_pos o) k g (w _ (by positivity)).1 j x)).trans_eq ?_
  congr 1
  ring

end Unpaired

end YMCS.Marked.Shell
end
