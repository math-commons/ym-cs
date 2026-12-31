import JetPinPolar
/-!
# Entrywise reconstruction of a quadratic series on the whole box

The factors of each monomial are coordinate evaluations. Use the
absolutely convergent series only at unit perturbations to evaluate
the matrix, then use finite sums for the arbitrary field.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type}

lemma two_slots {n : ℕ} (h : n = 2) (c : Fin n → Pin ι) :
    ∃ a b : Pin ι, ∀ X : ι → Colour.Triple,
      (∏ j, readPin X (c j)) = readPin X a * readPin X b := by
  subst n
  exact ⟨c 0,c 1,fun X => Fin.prod_univ_two (fun j => readPin X (c j))⟩

variable (V : Input ι α Colour.Triple ℂ) (P : Parameters) (v : α → ℂ)

lemma probe_box (i j : Pin ι) {r : ℝ} (h : |r| ≤ 1) (x : ι) :
    ‖probeAt i j r x‖ ≤ P.δ/P.t :=
  ((probe_pulse i j h).1 x).trans ((le_div_iff₀ P.tp).mpr (by simpa using P.td))

def readCoords := ∀ a j, ∃ i : Axis, ∀ x, V.coord a j x = x i

variable [Fintype ι] (X : ι → Colour.Triple)

lemma atom_polar (u : readCoords V) (h : ∀ i, ‖X i‖ ≤ P.δ/P.t) (a : α) :
    reconstruct (fun Y => second V P v Y a) X = second V P v X a := by
  by_cases g : V.p a = 2 ∧ V.d a = 2
  · choose c e using u a
    obtain ⟨b,d,r⟩ := two_slots g.2 (fun j => (V.loc a j,c j))
    let w : ℂ := v a * (P.t:ℂ)^V.p a * V.coeff a
    have atom (Y : ι → Colour.Triple) (y : ∀ i, ‖Y i‖ ≤ P.δ/P.t) :
        second V P v Y a = (readPin Y b:ℂ) * (readPin Y d:ℂ) * w := by
      have t := r Y
      simp only [readPin] at t
      simp only [second,if_pos g,letter,Input.term,clip_in P Y y,e,t,
        Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,w,readPin]
      ring
    rw [atom X h,← product_polar X b d w]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only
    rw [atom _ (probe_box P i j (by norm_num : |(1:ℝ)| ≤ 1)),
      atom _ (probe_box P i j (by norm_num : |(-1:ℝ)| ≤ 1))]
  simp [reconstruct,second,g]

variable [LinearOrder ι] (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P)
include hv row

omit [Fintype ι] in
lemma probe_sum (i j : Pin ι) {r : ℝ} (h : |r| ≤ 1) :
    HasSum (second V P v (probeAt i j r)) (quadratic V P v (probeAt i j r)) := by
  suffices Summable (second V P v (probeAt i j r)) from this.hasSum
  refine Summable.of_norm_bounded (total V P v _ (probe_pulse i j h) hv row).1 ?_
  intro a
  rw [second]
  split
  · exact le_rfl
  simp

theorem polar (u : readCoords V) (h : ∀ i, ‖X i‖ ≤ P.δ/P.t) :
    quadratic V P v X = reconstruct (quadratic V P v) X := by
  have t : HasSum (fun a => reconstruct (fun Y => second V P v Y a) X)
      (reconstruct (quadratic V P v) X) := by
    exact hasSum_sum fun i _ => hasSum_sum fun j _ =>
      ((probe_sum V P v hv row i j (by norm_num : |(1:ℝ)| ≤ 1)).sub
        (probe_sum V P v hv row i j (by norm_num : |(-1:ℝ)| ≤ 1))).mul_left
          ((readPin X i:ℂ) * (readPin X j:ℂ))
  exact (tsum_congr (fun a => (atom_polar V P v X u h a).symm)).trans t.tsum_eq

#print axioms polar
end YMCS.Curvature.Jet.Sparse
end
