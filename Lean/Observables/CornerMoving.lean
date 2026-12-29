import CornerEight

/-!
# Arbitrary integer lifts and transport of the affine reflections through refinement
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

variable {Y : α → B.Sites} {D : Period} {a : Plan m} {b : Plan n}
open ThermalBound (Scalar)
open Five.Exterior.Counts (Start)

def Batch.Follows (B : Batch I) (φ : Filter α) (G : α → Mesh 1) (Y : α → B.Sites) :=
  ∀ i j d, Tendsto (fun u => (G u).a * (Y u i j d:ℝ)) φ (𝓝 ((B.plan i).pos j d))

def Batch.observe (B : Batch I) (X : B.Sites) (w : Mesh 1) (i : I) :
    Observation 1 (B.width i) :=
  ⟨w,B.nodes X w.sides i,
    fun j d => (winding_exists (n:=(w.sides d).val) (X i j d)).choose⟩

omit [Fintype I] in
lemma Batch.Follows.lift (h : B.Follows φ G Y) (i : I) (v : Tendsto G φ (approach thermalNode D))
    (a : Clear (B.plan i) D) :
    Tendsto (fun u => B.observe (Y u) (G u) i) φ
      (approach fieldNode (location (B.plan i) D)) := by
  have y := tendsto_comap_iff.mp v
  refine tendsto_comap_iff.mpr (y.fst_nhds.prodMk_nhds (y.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun d => ?_)))
  have z := tendsto_pi_nhds.mp y.snd_nhds d
  change Tendsto (fun u => (G u).a * (((G u).sides d).val:ℝ)) _ (𝓝 (D d)) at z
  refine ((h i j d).div z (a.1 d).ne').congr fun u => ?_
  exact (mul_div_mul_left _ _ (G u).pos.ne').trans
    (winding_exists (n:=((G u).sides d).val) (Y u i j d)).choose_spec.symm

omit [Fintype I] in
lemma Batch.Follows.pair (h : B.Follows φ G Y)
    (v : Tendsto (fun u => (G u).a) φ (𝓝 0)) (d : Axis) :
    (B.duo d).Follows φ G (fun u => B.duoSites (Y u) d) := by
  intro i j k
  change Fin (B.width i.1+B.width i.2) at j
  induction j using Fin.addCases with
  | left j =>
    simpa only [duoSites,duo,pairPlan,Fin.append_left] using h i.1 j k
  | right j =>
    simp only [duoSites,duo,pairPlan,Fin.append_right,Function.comp_apply,negateAxis,reverseTick]
    by_cases p : k=d
    · have z := (h i.2 j k).neg.sub v
      rw [sub_zero] at z
      simp only [p,if_true,Int.cast_sub,Int.cast_neg,Int.cast_one,mul_sub,mul_neg,mul_one]
      subst k
      exact z
    simp only [p,if_false]
    exact h i.2 j k

#print axioms Batch.Follows.lift
#print axioms Batch.Follows.pair

end YMCS.Marked.Corner.Clover
