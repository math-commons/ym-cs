import LoopStepSeamStretch
/-!
# Uniform projection estimate with a finite number of separated occupied slots
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Bundle
open scoped Kronecker Matrix.Norms.L2Operator

abbrev Piece := List Layer × Mat

def block (p : Piece) : Mat := (p.1.map frame).prod * p.2
def projected (p : Piece) : Mat := alt * p.2

structure Long (s : ℝ) (p : Piece) : Prop where
  det : ∀ v ∈ p.1, v.1.det = 1
  joint : ‖(p.1.map Bundle.joint).prod‖ ≤ 1
  drift : s ≤ (p.1.map Prod.snd).sum
  hit : ‖p.2‖ ≤ 1

lemma alt_norm : ‖alt‖ ≤ 1 := by
  have a := prop_norm (x:=0) le_rfl
  simpa [prop] using a

lemma Long.block_norm {s : ℝ} {p : Piece} (a : Long s p) (b : 0 ≤ s) : ‖block p‖ ≤ 1 := by
  rw [block,collapse]
  exact (norm_mul_le ..).trans
    (mul_le_one₀ ((norm_mul_le ..).trans (mul_le_one₀ a.joint (norm_nonneg _)
      (gate_small (b.trans a.drift)))) (norm_nonneg _) a.hit)

lemma Long.error {s : ℝ} {p : Piece} (a : Long s p) :
    ‖block p - projected p‖ ≤ Real.exp (-4*s) := by
  rw [block,projected,← Matrix.sub_mul]
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) a.hit).trans ?_)
  refine (stretch a.det a.joint).trans (Real.exp_le_exp.mpr ?_)
  linarith [a.drift]

theorem word {s : ℝ} {L : List Piece} (a : ∀ p ∈ L, Long s p) (b : 0 ≤ s) :
    ‖(L.map projected).prod‖ ≤ 1 ∧
    ‖(L.map block).prod - (L.map projected).prod‖ ≤ L.length * Real.exp (-4*s) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨n,e⟩ := ih (fun q h => a q (by simp [h]))
    have u := a p (by simp)
    have t : ‖projected p‖ ≤ 1 := (norm_mul_le ..).trans
      (mul_le_one₀ alt_norm (norm_nonneg _) u.hit)
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine ⟨(norm_mul_le ..).trans (mul_le_one₀ t (norm_nonneg _) n),?_⟩
    have f := (norm_mul_le (block p) ((L.map block).prod - (L.map projected).prod)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (u.block_norm b)).trans e)
    have g := (norm_mul_le (block p - projected p) (L.map projected).prod).trans
      ((mul_le_of_le_one_right (norm_nonneg _) n).trans u.error)
    rw [show block p * (L.map block).prod - projected p * (L.map projected).prod =
      block p * ((L.map block).prod - (L.map projected).prod) +
      (block p - projected p) * (L.map projected).prod by noncomm_ring,add_mul,one_mul]
    exact (norm_add_le ..).trans (add_le_add f g)

end Bundle

end Step

#print axioms Step.Bundle.alt_norm
#print axioms Step.Bundle.Long.block_norm
#print axioms Step.Bundle.Long.error
#print axioms Step.Bundle.word

end YMCS.Torus.WilsonLoop.Time
