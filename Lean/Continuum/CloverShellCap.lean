import CloverShellLevel
/-! Uniform exponential face control at every admissible shape, including the explicit half-box price for the paired law. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {δ : ℝ} {i : ℕ}

def halfCost (k : ℤ) (δ : ℝ) (r : Mesh 1) :=
  Real.log (ratio (slab (blocks δ r)) (beta 1 r.a) k)

lemma bounded_free (a : Tendsto (fun i => (r i).a) l (𝓝 0)) (p : 0 < δ) (k : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, |free (beta 1 (r i).a) k (blocks δ (r i))| ≤ C := by
  obtain ⟨z,t⟩ := free_limit a p k
  refine ⟨|z|+1,by positivity,?_⟩
  filter_upwards [t.abs.eventually (gt_mem_nhds (lt_add_one |z|))] with i e
  exact le_of_lt e

theorem rectangular (k : ℤ) (h : L ∈ sizes) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ᶠ r : Mesh 1 in approach thermalNode L,
      ∀ e : Site r.sides × Axis, ∀ s : ℝ,
        let y := Real.exp (A + 11/2 * halfCost k δ r - beta 1 r.a*s/128)
        probability (Torus.gauge (beta 1 r.a)) e s ≤ y ∧
        probability (paired (beta 1 r.a) k) e s ≤ y := by
  have a : Tendsto (fun r : Mesh 1 => r.a) (approach thermalNode L) (𝓝 0) :=
    (tendsto_comap_iff.mp tendsto_id).fst_nhds
  obtain ⟨δ,p,t⟩ := room h
  obtain ⟨U,v,f⟩ := bounded_free (r:=id) a p 0
  obtain ⟨V,w,g⟩ := bounded_free (r:=id) a p k
  obtain ⟨C,y,q⟩ := cube_tails k
  refine ⟨δ,(33*(U+V)+C)/8,p,by positivity,?_⟩
  filter_upwards [fits_cube p t,log_fit (r:=id) a p,f,g,(large_beta (r:=id) a).eventually q]
    with r d e u z b x s
  have m := level_bounds (i:=blocks δ r) (k:=k) (C:=U+V) (beta_pos r).le
    (u.trans (le_add_of_nonneg_right w.le)) (z.trans (le_add_of_nonneg_left v.le))
  have j := compare_tails (blocks_pos δ r) d (beta_pos r).le (b _ (blocks_pos δ r) e)
    m x.1 s x.2
  rw [show (11*(3*(U+V)+4*Real.log (ratio (slab (blocks δ r)) (beta 1 r.a) k))+C)/8 =
    (33*(U+V)+C)/8 + 11/2 * halfCost k δ r by unfold halfCost; ring] at j
  exact j

end YMCS.Marked.Shell
end
