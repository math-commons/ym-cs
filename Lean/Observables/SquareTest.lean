import SquareCubes

/-!
# A single aspect-two purity measurement on the signed regulator
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y R S g z t ε : ℝ} {k : ℤ} {P : Period → ℝ}

def SquareTest (g : ℝ) (k : ℤ) (S R : ℝ) :=
  ∃ᶠ o in shapeFilter S R (2,2), 13/14 ≤ rawMoment g k o 2

lemma square_limit (p : 0 < g) (a : Candidate g k P) (c : 0 < R) (b : 0 < S) :
    Tendsto (fun o => rawMoment g k o 2) (shapeFilter S R (2,2))
      (𝓝 (purity (box P R) 2 2)) := by
  simpa only [purity,probMoment,logPower,Nat.cast_ofNat] using
    (raw_moment_limit (u:=(2,2)) (m:=2) p a c b (by norm_num) (by norm_num) (by decide))

lemma SquareTest.lower (f : SquareTest g k S R) (p : 0 < g) (a : Candidate g k P)
    (c : 0 < R) (b : 0 < S) : 13/14 ≤ purity (box P R) 2 2 :=
  ge_of_tendsto_of_frequently (square_limit p a c b) f

lemma unpriced (p : 0 < g) (a : Candidate g k P) (c : 0 < R) : Trace (box P R) := by
  have h := actual_trace p a c 0
  rwa [show slide P 0 = P by funext L; simp [slide]] at h

theorem square_to_cubes (p : 0 < g) (a : Candidate g k P) (c : 0 < R) (b : 0 < S)
    (u : 13/14 ≤ purity (box P R) 2 2) : TwoCubes g k S (1024*R) := by
  have d : 0 < 1024*R := by positivity
  have v := square_doubles (unpriced p a c) (unpriced p a d) u
  haveI := base_live b d
  exact ((raw_double_limit p a d b).eventually (lt_mem_nhds v)).frequently.mono
    fun _ w => le_of_lt w

theorem TwoCubes.square (f : TwoCubes g k S R) (p : 0 < g) (a : Candidate g k P)
    (c : 0 < R) (b : 0 < S) : SquareTest g k S R := by
  have v := ge_of_tendsto_of_frequently (raw_double_limit p a c b) f
  have i : (2:ℝ) ∈ Set.Icc 1 2 := by norm_num
  have q : 13/14 < purity (box P R) 2 2 :=
    lt_of_lt_of_le (by norm_num : (13:ℝ)/14 < 399/400)
      (v.trans (exp_le_exp.mpr (double_density (unpriced p a c) i i)))
  haveI : (shapeFilter S R (2,2)).NeBot :=
    thermal_samples b _ (cell_live c (by norm_num; positivity) (by norm_num; positivity))
  exact ((square_limit p a c b).eventually (lt_mem_nhds q)).frequently.mono
    fun _ w => le_of_lt w

theorem square_iff (p : 0 < g) (a : Candidate g k P) (b : 0 < S) :
    (∃ R, 0 < R ∧ SquareTest g k S R) ↔ ∃ R, 0 < R ∧ Result (box P R) 1 := by
  rw [← two_cube_iff p a b]
  constructor
  · rintro ⟨R,c,f⟩
    exact ⟨1024*R,by positivity,square_to_cubes p a c b (f.lower p a c b)⟩
  rintro ⟨R,c,f⟩
  exact ⟨R,c,f.square p a c b⟩

#print axioms square_limit
#print axioms SquareTest.lower
#print axioms unpriced
#print axioms square_to_cubes
#print axioms TwoCubes.square
#print axioms square_iff

end YMCS.Five.Exterior.Slab
