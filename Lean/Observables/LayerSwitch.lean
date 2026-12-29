import LayerIntegral

/-!
# Replace just one insertion at a time on a common pair of levels
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open YMCS.Torus.Cells
variable {s : ℝ} {I : Laws (Cells.fine l M)}


def front (n j : ℕ) := (univ : Finset (Fin n)).filter fun i => i.val < j
def back (n j : ℕ) := (univ : Finset (Fin n)).filter fun i => j ≤ i.val

lemma front_next (i : Fin n) : front n (i.val+1) = insert i (front n i.val) := by
  ext j
  simp only [front,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
  omega

lemma back_next (i : Fin n) : back n i.val = insert i (back n (i.val+1)) := by
  ext j
  simp only [back,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
  omega

def hybridRead (s : ℝ) (I : Laws (Cells.fine l M))
    (f : Fin n → Field (Cells.fine l M) → ℂ) (g : Fin n → Field M → ℂ) (j : ℕ) :=
  pairRead s I (fun U => ∏ i ∈ front n j, f i U) (fun V => ∏ i ∈ back n j, g i V)

def replaceOne (s : ℝ) (I : Laws (Cells.fine l M))
    (f : Fin n → Field (Cells.fine l M) → ℂ) (g : Fin n → Field M → ℂ) (i : Fin n) :=
  oneChange s I (fun U => ∏ j ∈ front n i.val, f j U) (f i)
    (fun V => ∏ j ∈ back n (i.val+1), g j V) (g i)

variable {f : Fin n → Field (Cells.fine l M) → ℂ} {g : Fin n → Field M → ℂ}

lemma replace_eq (hs : 0 ≤ s) (I : Laws (Cells.fine l M))
    (p : ∀ i, Continuous (f i)) (q : ∀ i, Continuous (g i)) (i : Fin n) :
    replaceOne s I f g i =
      hybridRead s I f g (i.val+1) - hybridRead s I f g i.val := by
  unfold replaceOne
  rw [one_change_eq hs I (continuous_finsetProd _ fun j _ => p j) (p i)
    (continuous_finsetProd _ fun j _ => q j) (q i)]
  have a : i ∉ front n i.val := by simp [front]
  have b : i ∉ back n (i.val+1) := by simp [back]
  simp only [hybridRead,front_next i,back_next i,prod_insert a,prod_insert b,
    mul_comm (f i _),mul_comm (g i _)]

theorem replace_all (hs : 0 ≤ s) (I : Laws (Cells.fine l M))
    (p : ∀ i, Continuous (f i)) (q : ∀ i, Continuous (g i)) :
    ∑ i, replaceOne s I f g i =
      I.normalizedProbe (fun U => ∏ i, f i U) -
      (I.out (Cut.whole l M) hs).normalizedProbe (fun V => ∏ i, g i V) := by
  simp only [replace_eq hs I p q]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => hybridRead s I f g (j+1) - hybridRead s I f g j),sum_range_sub]
  have u : front n n = univ := by ext i; simp [front]
  have v : back n n = ∅ := by ext i; simp [back,i.isLt]
  have a : front n 0 = ∅ := by ext i; simp [front]
  have b : back n 0 = univ := by ext i; simp [back]
  simp only [hybridRead,u,v,a,b,prod_empty]
  rw [pair_fine hs I (continuous_finsetProd _ fun i _ => p i),pair_coarse hs I]

def scaledField (A : Locations n) (P : Fin n → Label) (F : ℝ) (X : Laws M)
    (i : Fin n) (U : Field M) :=
  ((4:ℂ)*((F:ℂ)/4)^4) * (fieldAt M A P i U - X.normalizedProbe (fieldAt M A P i))

lemma field_cont (A : Locations n) (P : Fin n → Label) (F : ℝ) (X : Laws M) (i : Fin n) :
    Continuous (scaledField A P F X i) :=
  continuous_const.mul ((Y_continuous 1 _ _).sub continuous_const)

lemma word_fields (A : Locations n) (P : Fin n → Label) (F : ℝ) (X : Laws M) :
    X.normalizedProbe (fun U => ∏ i, scaledField A P F X i U) = word A P F X := by
  simp only [Laws.normalizedProbe,Laws.probe,scaledField,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,word,mul_pow,mul_assoc,integral_const_mul,mul_div_assoc]

def stepPrice (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n) (P : Fin n → Label)
    (F : ℝ) (d : ℕ) (i : Fin n) :=
  let J := outputLaw l τ k d (l.val*F) (Cells.fine l M)
  let K := outputLaw l τ k (d+1) F M
  replaceOne (max (F/τ) 0) J (scaledField A P (l.val*F) J) (scaledField A P F K) i

theorem step_eq (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (F : ℝ) (d : ℕ) :
    ∑ i, stepPrice l τ k M A P F d i =
      outputWord l τ k (Cells.fine l M) A P (l.val*F,d) -
      outputWord l τ k M A P (F,d+1) := by
  let J := outputLaw l τ k d (l.val*F) (Cells.fine l M)
  let K := outputLaw l τ k (d+1) F M
  have a := replace_all (le_max_right (F/τ) 0) J
    (field_cont A P (l.val*F) J) (field_cont A P F K)
  change _ = J.normalizedProbe _ - K.normalizedProbe _ at a
  rw [word_fields,word_fields] at a
  exact a

#print axioms front_next
#print axioms back_next
#print axioms replace_eq
#print axioms replace_all
#print axioms field_cont
#print axioms word_fields
#print axioms step_eq

end YMCS.Marked.XJ.Match.Compatible
