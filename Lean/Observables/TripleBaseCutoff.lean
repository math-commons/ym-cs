import TripleBaseMesh

/-!
# Convergence of one weighted comparison of three bare signed traces
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {H : ℝ} {W : Spectrum (Stress.rect Q)} {o : Mesh S}

theorem weighted_limit (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < L)
    (K : ℝ) (j : ℕ) :
    Tendsto (weighted g k K j) (base S L) (𝓝 (total (box P L) K (ratio j))) := by
  have h := ratio_pos j
  have b := mul_pos h u
  have c := mesh_log p a s (cell_live u u u) (show Tendsto id (base S L) (base S L) from tendsto_id)
  have e := mesh_log p a s (cell_live b u u) (tube_limit S _ j)
  have v := mesh_log p a s (cell_live b (by positivity) (by positivity)) (wide_limit S L j)
  have eq : total (box P L) K (ratio j) = compute K (ratio j)
      (relative P S (cell L L L)) (relative P S (cell (ratio j*L) L L))
      (relative P S (cell (ratio j*L) (3*L) (3*L))) := by
    simp only [total,strip,spread,box,one_mul,compute,relative,slide]
    simp [ObservationGrid.cell,massVol]
    field_simp
    ring
  rw [eq]
  exact ((c.sub (e.div_const _)).add (((e.sub (v.div_const 9)).div_const _).const_mul
    (coefficient K))).congr fun o => (weighted_cancel p k K j o).symm

def OneBound (g : ℝ) (k : ℤ) (S L : ℝ) (r : ℕ) (K : ℝ) (j : ℕ) :=
  ∃ᶠ o in base S L, weighted g k K j o ≤ cap r

theorem Budget.sufficient (b : Budget r K τ N) (p : 0 < g) (a : Candidate g k P)
    (s : 0 < S) (q : 0 < r) (u : 0 < L) (h : K ≤ ratio j) (w : OneBound g k S L r K j) :
    Stable (Stress.rect P) r :=
  b.long p a u q h (le_of_tendsto_of_frequently (weighted_limit p a s u K j) w)

#print axioms weighted_limit
#print axioms Budget.sufficient

end YMCS.Five.Exterior.Slab.AlongTime.Window
