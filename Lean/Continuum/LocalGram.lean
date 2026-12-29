import LocalReflect
/-! Reflection in all degrees on the intrinsic (torus-centered) fields. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Half Reversal Bridge.Plane
open scoped ComplexConjugate ComplexOrder
namespace LinkRP
variable {r : ℕ}

variable {ι J : Type} [Fintype ι]

def word (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N) (U : Field N) : ℂ :=
  ∏ i, localQ a β k (p i) (x i) U

lemma word_cont (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N) :
    Continuous (word a β k p x) :=
  continuous_finsetProd _ fun _ _ => local_cont _ _ _ _ _

lemma word_star (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N) (U : Field N) :
    conj (word a β k p x (reflectField U)) =
      signs p * word a β k p (reflectSite ∘ x) U := by
  simp only [word,signs,map_prod,local_reflected,map_mul,conj_parity,local_real,
    Finset.prod_mul_distrib,Function.comp_apply]

theorem local_gram (k : ℤ) (d : ι → ℕ) (p : ∀ i, Fin (d i) → Label)
    (f : ∀ i, Fin (d i) → J) (c : ι → ℂ) (w : Window 1 J) :
    0 ≤ ∑ i, ∑ j, weight c p i j *
      localRead k (Fin.append (p i) (p j)) (observe (f i) (f j) w) := by
  let a := w.grid.a
  let b := beta 1 a
  let x (i : ι) := w.node ∘ f i
  let F (i : ι) := word a b k (p i) (x i)
  let G (j : ι) (U) := signs (p j) * word a b k (p j) (reflectSite ∘ x j) U
  have hb : 0 ≤ b := by
    have ha : 0 < a := w.grid.pos
    unfold b beta
    positivity
  have q (i U) : F i (fill (early w.even U)) = F i U := by
    refine prod_congr rfl fun z _ => local_patch w.even a b k (p i z) _ (w.inside (f i z)) U
  have t := link_form w.even hb k F G (fun _ => word_cont _ _ _ _ _)
    (fun _ => continuous_const.mul (word_cont _ _ _ _ _)) q
    (fun j => word_star a b k (p j) (x j)) c
  refine t.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  have u (U) : F i U * G j U =
      signs (p j) * (F i U * word a b k (p j) (reflectSite ∘ x j) U) := mul_left_comm _ _ _
  simp only [u,factor_out,weight,localRead,prodMean,observe,Fin.prod_univ_add,
    Fin.append_left,Fin.append_right,Function.comp_apply]
  rw [← mul_assoc]
  rfl

theorem local_bound (k : ℤ) (d : ι → ℕ) (p : ∀ i, Fin (d i) → Label)
    (f : ∀ i, Fin (d i) → J) (w : Window 1 J) :
    boundedBySquares p (fun i j =>
      localRead k (Fin.append (p i) (p j)) (observe (f i) (f j) w)) :=
  bound_form (fun c => local_gram k d p f c w)

end LinkRP

end YMCS.Marked
end
