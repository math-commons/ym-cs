import MeanFourth
/-!
# Filling the commutator of two paths with one square per pair of steps
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


section
variable {X D G : Type} [AddCommGroup X] [Group G] (A : Links X D G) (D₀ : InvariantDistance G)
    {ε : ℝ} (price : ∀ x i j, A.plaquette D₀ x i j ≤ ε)

include price in
lemma commute (x : X) (p q : List D) :
    D₀.d (A.along x (p++q)) (A.along x (q++p)) ≤ p.length * (q.length:ℝ) * ε := by
  induction p generalizing x with
  | nil => simp [D₀.zero]
  | cons i w ih =>
    have h₁ : D₀.d (A.along x ((i::w)++q)) (A.along x (i::(q++w))) ≤
        w.length * (q.length:ℝ) * ε := by
      rw [List.cons_append,Links.along,Links.along,D₀.left]
      exact ih _
    have h₂ := A.move D₀ x i q w (fun _ _ j k => price _ j k)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (D₀.triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring

include price in
lemma commutator (x : X) (p q : List D) :
    D₀.d (A.along x ((p++q)++A.backward (q++p))) 1 ≤ p.length * (q.length:ℝ) * ε := by
  have h : A.endAt x (p++q) = A.endAt x (q++p) := by
    simp [Links.endAt,add_comm]
  rw [Links.join,h,(A.reverse_along x (q++p)).1]
  have u := commute A D₀ price x p q
  rw [← D₀.right (A.along x (q++p))⁻¹,mul_inv_cancel] at u
  exact u

end

lemma box_word (x : Plane.Base N) (a b : ℕ) :
    (Spatial.box x a b).word =
      ((WilsonLoop.forward 0 a ++ WilsonLoop.forward 1 b) ++
      (randomLinks N).backward (WilsonLoop.forward 1 b ++ WilsonLoop.forward 0 a)) := by
  simp [Spatial.box,rectangle,WilsonLoop.forward,Links.backward,randomLinks,links]

#print axioms commute
#print axioms commutator
#print axioms box_word

end YMCS.Torus.WilsonLoop.Average
