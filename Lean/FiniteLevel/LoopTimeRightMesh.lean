import LoopTimeStratum
import LoopTimeUniform
/-!
# Right continuity of the lattice diagonal and an exact uniformity test for contact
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

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal InnerProductSpace
open UnitTime

lemma floor_right {j : I} (p : 0 < G.mesh j) (r : ℝ) :
    ∀ᶠ t : ℝ≥0 in 𝓝 0, G.round j (r+t) = G.round j r := by
  have k : ContinuousAt (fun t : ℝ≥0 => (r+t)/G.mesh j) 0 := by fun_prop
  have h : ∀ᶠ t : ℝ≥0 in 𝓝 0, (r+t)/G.mesh j < ⌊r/G.mesh j⌋ + (1:ℝ) :=
    k.eventually (gt_mem_nhds (by simp))
  filter_upwards [h] with t q
  exact Int.floor_eq_iff.mpr ⟨(Int.floor_le _).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right t.2) p.le),q⟩

lemma retime_right {j : I} (p : 0 < G.mesh j) (w : Tape ℝ) :
    ∀ᶠ t : ℝ≥0 in 𝓝 0, retime (G.round j) (move t w) = retime (G.round j) w := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons x w ih =>
    filter_upwards [floor_right p x.1,ih] with t a b
    simp only [move,retime_cons] at b ⊢
    rw [a,b]

def rightTape (x : History) (t : ℝ≥0) : Tape ℝ := reverse x.word ++ move (t:ℝ) x.word

lemma thermal_right {j : I} (p : 0 < G.mesh j) (x : History) (l : ℕ) :
    ∀ᶠ t : ℝ≥0 in 𝓝 0, G.thermal l (rightTape x t) j = G.thermal l (rightTape x 0) j := by
  filter_upwards [retime_right p x.word] with t h
  simp only [thermal,sample,rightTape,retime_append,h,NNReal.coe_zero,move_zero]

def UniformRight (G : Grid I) (f : Filter I) (l : ℕ) (S : Data) : Prop :=
  ∀ x : History, TendstoUniformlyOn (fun j t => G.thermal l (rightTape x t) j)
    (fun t => S (rightTape x t)) f (Set.Icc 0 1)

theorem UniformRight.noJump [f.NeBot] (a : G.Grows f) (u : G.UniformRight f l S) :
    NoJump S := by
  intro x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε h
  obtain ⟨j,p,b⟩ := (a.pos.and (Metric.tendstoUniformlyOn_iff.mp (u x) (ε/2) (by positivity))).exists
  filter_upwards [thermal_right p x l,gt_mem_nhds (zero_lt_one : (0:ℝ≥0)<1)] with t q r
  have c := b t ⟨zero_le,r.le⟩
  rw [q] at c
  exact (dist_triangle_right (S (rightTape x t)) (S (rightTape x 0))
    (G.thermal l (rightTape x 0) j)).trans_lt
    ((add_lt_add c (b 0 ⟨le_rfl,zero_le_one⟩)).trans_eq (add_halves ε))

theorem HasLimit.uniformRight_iff [f.NeBot] (a : G.HasLimit f l S) :
    G.UniformRight f l S ↔ NoJump S := by
  refine ⟨UniformRight.noJump a.grows,fun c x => ?_⟩
  let P : Family ℝ≥0 := retime (fun r (_ : ℝ≥0) => -r) x.word ++
    retime (fun r (t : ℝ≥0) => r+(t:ℝ)) x.word
  have h (z) (t : z ∈ P) : Continuous z.1 := by
    rcases List.mem_append.mp t with p|p <;>
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp p <;> dsimp <;> fun_prop
  have e (t) : realize P t = rightTape x t := by
    simp only [realize,P,retime_append,retime_retime,reverse,rightTape,move]
  simpa only [e] using a.uniform c h (isCompact_Icc (a := (0:ℝ≥0)) (b := 1))

end Grid

#print axioms Grid.floor_right
#print axioms Grid.retime_right
#print axioms Grid.thermal_right
#print axioms Grid.UniformRight.noJump
#print axioms Grid.HasLimit.uniformRight_iff

end YMCS.Torus.WilsonLoop.Time
