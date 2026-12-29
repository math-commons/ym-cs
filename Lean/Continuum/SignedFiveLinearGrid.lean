import SignedFiveRoomScale
import SignedFiveDistribute
/-! Simultaneous energy suppression in a number of cells proportional to inverse spacing. -/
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


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

lemma share_le (p : 0 < i) (w : 0 ≤ C) : share i C ≤ C :=
  div_le_self w (by exact_mod_cast (show 1 ≤ 2*i by omega))

lemma load_le (p : 0 < i) (c : 0 ≤ C) (d : 0 ≤ D) (e : 0 ≤ E) :
    loadPrice i H E D C ≤ H+E+D+C :=
  add_le_add (add_le_add (add_le_add le_rfl (share_le p e)) (share_le p d)) (share_le p c)

def LinearGrid (β : ℝ) (k : ℤ) (r i : ℕ) (N : Shape) (B : ℝ) :=
  ∀ (n : ℕ), n ≤ i → ∀ (f : Probe) (t : ℝ), laid (radius r) 1 N (cellTest r i) f n t →
    readout β k N f ≤ exp (n*B-β*t/16)

theorem linear_grid (k : ℤ) (h : L ∈ sizes) (r : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      LinearGrid (beta 1 q.a) k r (blocks δ q) q.sides B := by
  obtain ⟨δ,a,z⟩ := space_scale (radius r) h
  obtain ⟨C,D,E,c,d,e,v⟩ := funded k (radius r) a h
  obtain ⟨H,l,y⟩ := cube_tilts 0
  have b := overhead_pos k r l
  refine ⟨δ,overhead k r H+E+D+C,a,by positivity,?_⟩
  filter_upwards [v,z,log_fit (r:=id) (spacing L) a,
    (large_beta (r:=id) (spacing L)).eventually y] with o q u j w n n₀ f t g
  have v₀ := blocks_pos δ o
  refine (q.run (B:=-(beta 1 o.a)/16) (H:=overhead k r H) c d e (u n n₀) g
    (fun _ _ _ b x => cell_bound (beta_pos o) k v₀ (w _ (by positivity)).1 j b x l)).trans
      (exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left (load_le (H:=overhead k r H) v₀ c.le d.le e.le)
    (Nat.cast_nonneg (α:=ℝ) n)]

end YMCS.Marked.Shell.LocalPhase
end
