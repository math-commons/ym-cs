import TripletReturn

/-!
# Reference cancellation for the cube endpoints and the intervening tube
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

def short (g : ℝ) (k : ℤ) (j : ℕ) (o : Mesh S) :=
  physicalLog g k o - physicalLog g k (cube j o) / ratio j ^ 3

lemma short_cancel (p : 0 < g) (k : ℤ) (j : ℕ) (o : Mesh S) :
    short g k j o = readLog g k o - readLog g k (cube j o) / ratio j ^ 3 := by
  simp only [short,readLog,subtract_log (positive_trace k) p,Complex.ofReal_re,log_exp,cube_volume]
  rw [show referenceLog g k o = referenceLog g k (cube j o) by rfl]
  have h := ratio_pos j
  field_simp
  ring

theorem short_limit (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < L)
    (j : ℕ) : Tendsto (short g k j) (base S L) (𝓝 (start (box P L) (ratio j))) := by
  have q := ratio_pos j
  have b := mul_pos q u
  have c := mesh_log p a s (cell_live u u u) (show Tendsto id (base S L) (base S L) from tendsto_id)
  have e := mesh_log p a s (cell_live b b b) (cube_limit S _ j)
  have eq : start (box P L) (ratio j) = relative P S (cell L L L) -
      relative P S (cell (ratio j*L) (ratio j*L) (ratio j*L)) / ratio j ^ 3 := by
    rw [cube_difference P L (P (refPeriod S)/S^3) q]
    simp only [cubeValue,Stress.rect,relative,slide]
    simp [ObservationGrid.cell,massVol]
    ring
  rw [eq]
  exact (c.sub (e.div_const _)).congr fun o => (short_cancel p k j o).symm

theorem long_limit (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < L)
    (j : ℕ) :
    Tendsto (reading g k j) (base S L) (𝓝 (ratio j * cost (box P L) (ratio j))) := by
  have q := ratio_pos j
  have b := mul_pos q u
  have c := mesh_log p a s (cell_live b u u) (tube_limit S _ j)
  have e := mesh_log p a s (cell_live b b b) (cube_limit S _ j)
  have eq : ratio j * cost (box P L) (ratio j) = relative P S (cell (ratio j*L) L L) -
      relative P S (cell (ratio j*L) (ratio j*L) (ratio j*L)) / ratio j ^ 2 := by
    rw [cost_eq q,mul_div_cancel₀ _ q.ne']
    simp only [box,one_mul,relative,slide]
    simp [ObservationGrid.cell,massVol]
    field_simp
    ring
  rw [eq]
  exact (c.sub (e.div_const _)).congr fun o => (cancel p k j o).symm

#print axioms short_cancel
#print axioms short_limit
#print axioms long_limit

end YMCS.Five.Exterior.Slab.AlongTime.Window
