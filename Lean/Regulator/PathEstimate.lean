import WilsonComparison

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}


namespace Estimate
open Prediction

/-- Finite word bounds uniform in the ambient shape. Words and their
coefficients can depend on the chosen one-step dilation. -/
abbrev Row := (M : Shape) → Angle M → Site M → ℂ
abbrev Cost := (M : Shape) → Angle M → ℝ

def Controlled (B : Cost) (f : Row) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ M u, ∑ x, Complex.normSq (f M u x) ≤ K * B M u

def faceCost : Cost := fun _ => faces
def linkCost : Cost := fun _ => Schur.links
def line (p : Word Axis) : Row := fun M u x => path (d M) u x p

lemma norm_add (a b : ℂ) : Complex.normSq (a+b) ≤
    2 * Complex.normSq a + 2 * Complex.normSq b := by
  simp only [Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (by positivity) (norm_add_le a b) 2).trans
    (by nlinarith [sq_nonneg (‖a‖ - ‖b‖)])

variable {B : Cost} {f g : Row}

lemma Controlled.zero (B : Cost) : Controlled B (fun _ _ _ => 0) :=
  ⟨0,le_rfl,fun _ _ => by simp⟩

lemma Controlled.change (h : Controlled B f)
    (e : ∀ M u x, g M u x = f M u x) : Controlled B g := by
  have eq : g = f := funext fun M => funext fun u => funext (e M u)
  exact eq.symm ▸ h

lemma Controlled.add (h : Controlled B f) (k : Controlled B g) :
    Controlled B (fun M u x => f M u x + g M u x) := by
  obtain ⟨a,ha,fa⟩ := h
  obtain ⟨b,hb,gb⟩ := k
  refine ⟨2*a+2*b,by positivity,fun M u => ?_⟩
  refine (sum_le_sum (fun x _ => norm_add (f M u x) (g M u x))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith [fa M u,gb M u]

lemma Controlled.scale (h : Controlled B f) (z : ℂ) :
    Controlled B (fun M u x => z * f M u x) := by
  obtain ⟨a,ha,fa⟩ := h
  refine ⟨Complex.normSq z * a,mul_nonneg (Complex.normSq_nonneg _) ha,fun M u => ?_⟩
  simp only [map_mul,← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (fa M u) (Complex.normSq_nonneg _)

lemma Controlled.shift (h : Controlled B f) (z : ∀ M, Site M) :
    Controlled B (fun M u x => f M u (x + z M)) := by
  obtain ⟨a,ha,fa⟩ := h
  refine ⟨a,ha,fun M u => ?_⟩
  exact (Equiv.sum_comp (Equiv.addRight (z M))
    (fun x => Complex.normSq (f M u x))).le.trans (fa M u)

lemma Controlled.sum {J : Type} [Fintype J] (v : J → Row) (h : ∀ j, Controlled B (v j)) :
    Controlled B (fun M u x => ∑ j, v j M u x) := by
  suffices ∀ s : Finset J, Controlled B (fun M u x => ∑ j ∈ s, v j M u x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Controlled.zero B
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

lemma face (i j : Axis) :
    Controlled faceCost (fun M u x => curl (d M) u x i j) := by
  refine ⟨2,by norm_num,fun M u => ?_⟩
  unfold faceCost faces
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  let a (i j) := ∑ x, Complex.normSq (curl (d M) u x i j)
  have p (i j) : 0 ≤ a i j := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  exact (single_le_sum (f := a i) (fun j _ => p i j) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, a i j)
      (fun i _ => sum_nonneg fun j _ => p i j) (mem_univ i))

lemma edge_bound (i : Axis) : Controlled linkCost (fun _ u x => u x i) := by
  refine ⟨1,zero_le_one,fun M u => ?_⟩
  rw [one_mul]
  exact single_le_sum (f := fun i => ∑ x, Complex.normSq (u x i))
    (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (mem_univ i)

theorem line_bound (p : Word Axis) : Controlled linkCost (line p) := by
  induction p with
  | nil => exact Controlled.zero _
  | cons a p ih =>
    have h : Controlled linkCost (fun M u x => edge (d M) u x a) := by
      rcases a with ⟨i,b⟩
      cases b
      · exact edge_bound _
      · exact (((edge_bound i).shift (fun M => -d M i)).scale (-1)).change
          (fun _ _ _ => by simp [edge,sub_eq_add_neg])
    exact h.add (ih.shift (fun M => signed (d M) a))

end Estimate

end
end YMCS.Torus.Schur
