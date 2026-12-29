import AspectMesh

/-!
# Continuum limit of the signed two-volume comparison
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

lemma tube_limit (S L : ℝ) (n : ℕ) :
    Tendsto (tube n) (base S L) (Band.atShape S (ratio n*L) L L) := by
  apply replicate_limit
  intro i
  fin_cases i <;> norm_num [ObservationGrid.cell,timeCopies,cast_copies]

lemma cube_limit (S L : ℝ) (n : ℕ) :
    Tendsto (cube n) (base S L) (base S (ratio n*L)) := by
  apply replicate_limit
  intro i
  rw [cast_copies]
  fin_cases i <;> rfl

theorem reading_limit (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < R)
    (n : ℕ) : Tendsto (reading g k n) (base S (length R n)) (𝓝 (ratio n * bill P R n)) := by
  have t := long u n
  have q := ratio_pos n
  have b := mul_pos q t
  have c := mesh_log p a s (cell_live b t t) (tube_limit S _ n)
  have e := mesh_log p a s (cell_live b b b) (cube_limit S _ n)
  have eq : ratio n * bill P R n = relative P S (cell (ratio n*length R n) (length R n)
      (length R n)) - relative P S (cell (ratio n*length R n) (ratio n*length R n)
      (ratio n*length R n)) / ratio n ^ 2 := by
    rw [bill,cost_eq q,mul_div_cancel₀ _ q.ne']
    simp only [box,one_mul,relative,slide]
    simp [ObservationGrid.cell,massVol]
    field_simp
    ring
  rw [eq]
  exact (c.sub (e.div_const _)).congr fun o => (cancel p k n o).symm

#print axioms tube_limit
#print axioms cube_limit
#print axioms reading_limit

end YMCS.Five.Exterior.Slab.AlongTime
