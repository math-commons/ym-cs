import NoiseExpansion

/-!
# Link polynomials for 2 by 2 entries and SU(2) path operations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Angular Real
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos
open YMCS.Torus.Vacuum.Slice (cont_factor)
variable {M : Shape} {s b c d R C : ℝ}
variable {f g : Field M → ℂ}
variable {T : Finset (Site M × Axis)}
open Matrix
variable {D E : Field M → Block} {G H : Field M → SU}


def BlockPoly (T : Finset (Site M × Axis)) (R b : ℝ) (D : Field M → Block) :=
  ∀ i j, LinkPoly T R b (fun W => D W i j)

lemma BlockPoly.mul (a : BlockPoly T R b D) (q : BlockPoly T R c E) (p : 0 ≤ R) :
    BlockPoly T R (2*(b*c)) (fun W => D W * E W) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two,two_mul]
  exact ((a i 0).mul (q 0 j) p).add ((a i 1).mul (q 1 j) p)

lemma BlockPoly.sub (a : BlockPoly T R b D) (q : BlockPoly T R c E) :
    BlockPoly T R (b+c) (fun W => D W - E W) :=
  fun i j => (a i j).sub (q i j)

lemma BlockPoly.scale (a : BlockPoly T R b D) (z : ℂ) :
    BlockPoly T R (‖z‖*b) (fun W => z • D W) := fun i j => (a i j).scale _

lemma BlockPoly.trace (a : BlockPoly T R b D) :
    LinkPoly T R (2*b) (fun W => (D W).trace) := by
  simp only [trace_fin_two,two_mul]
  exact (a 0 0).add (a 1 1)

lemma blocks_sum {ι : Type} (U : Finset ι) {f : ι → Field M → Block}
    (q : ∀ i ∈ U, BlockPoly T R b (f i)) :
    BlockPoly T R (U.card*b) (fun W => ∑ i ∈ U, f i W) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact poly_sum _ (fun k h => q k h i j)

def PathPoly (T : Finset (Site M × Axis)) (R b : ℝ) (G : Field M → SU) :=
  BlockPoly T R b (fun W => (G W).val)

lemma path_single (R : ℝ) {e : Site M × Axis} (h : e ∈ T) :
    PathPoly T R R (fun W => W e) := fun i j => poly_entry h i j _

lemma PathPoly.mul (a : PathPoly T R b G) (q : PathPoly T R c H) (p : 0 ≤ R) :
    PathPoly T R (2*(b*c)) (fun W => G W * H W) := BlockPoly.mul a q p

lemma LinkPoly.neg (a : LinkPoly T R b f) : LinkPoly T R b (fun W => -f W) := by
  simpa only [norm_neg,norm_one,one_mul,neg_one_mul] using a.scale (-1)

lemma PathPoly.inv (a : PathPoly T R b G) :
    PathPoly T R b (fun W => (G W)⁻¹) := by
  intro i j
  simp only [inv_adjugate,adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact a 1 1
  · exact (a 0 1).neg
  · exact (a 1 0).neg
  · exact a 0 0

lemma four_links {Z W : Field M → SU} (p : 0 ≤ R)
    (a : PathPoly T R R G) (b : PathPoly T R R H)
    (c : PathPoly T R R Z) (d : PathPoly T R R W) :
    PathPoly T R (8*R^4) (fun V => G V * H V * Z V * W V) := by
  rw [show 8*R^4 = 2*(2*(2*(R*R)*R)*R) by ring]
  exact ((a.mul b p).mul c p).mul d p

#print axioms BlockPoly.mul
#print axioms BlockPoly.sub
#print axioms BlockPoly.scale
#print axioms BlockPoly.trace
#print axioms blocks_sum
#print axioms path_single
#print axioms PathPoly.mul
#print axioms LinkPoly.neg
#print axioms PathPoly.inv
#print axioms four_links

end YMCS.Marked.XJ.Match.Compatible
