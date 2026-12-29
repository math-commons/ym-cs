import CutUpdate

/-!
# Each conditional class uses at most one unit of the common trace budget
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Matrix
open scoped ComplexOrder MatrixOrder
open Strip.Cutoff
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C Q P : Matrix I I ℂ} {d : ℝ}

variable {ζ ι : Type} [Fintype ι] [Fintype ζ]
    {F : FieldM ι I} {p : ι → ℝ} {a v : ζ → ℝ} {q : ζ → ι → ℝ}
    {r : ℕ}

omit [Fintype ζ] in
theorem join_classes (s : Finset ζ) (M : FieldM ζ I)
    (h : ∀ i, (M i).PosSemidef) (t : ∀ i, (M i).trace.re = 1) :
    ∃ P : Matrix I I ℂ, P.PosSemidef ∧ (1-P).PosSemidef ∧ P.trace.re ≤ s.card ∧
      ∀ i ∈ s, ((1-P)*M i).trace.re ≤ 1 - (M i * M i).trace.re := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,PosSemidef.zero,by simpa using (PosSemidef.one (n:=I) (R:=ℂ)),
      by simp,by simp⟩
  | @insert x s e ih =>
    obtain ⟨P,o,l,c,g⟩ := ih
    obtain ⟨B,b,u,z,k⟩ := allocate l (by rwa [sub_sub_cancel]) (h x) (t x)
    refine ⟨P+B,o.add b,by rwa [← sub_sub],?_,?_⟩
    · rw [trace_add,Complex.add_re,card_insert_of_notMem e,Nat.cast_add,Nat.cast_one]
      exact add_le_add c z
    intro i j
    rw [← sub_sub]
    rcases mem_insert.mp j with rfl|m
    · exact k
    rw [Matrix.sub_mul,trace_sub,Complex.sub_re]
    exact le_trans (sub_le_self _ (Words.trace_pair b (h i))) (g i m)

def GroupCost (p : ι → ℝ) (F : FieldM ι I) (r : ℕ) (d : ℝ) :=
  ∃ (ζ : Type) (_ : Fintype ζ) (a : ζ → ℝ) (q : ζ → ι → ℝ) (v : ζ → ℝ),
    Fintype.card ζ ≤ r ∧ Split p a q ∧ (∀ z, Estimate (q z) F (v z)) ∧
      softness p F + ∑ z, a z * v z ≤ d

/-- No fluctuation between the conditional means is charged. They
can point in different directions and need not be mutually orthogonal. -/
theorem GroupCost.effect (g : GroupCost p F r d) (h : ∀ i, (F i).PosSemidef)
    (t : ∀ i, (F i).trace.re = 1) :
    ∃ P : Matrix I I ℂ, P.PosSemidef ∧ (1-P).PosSemidef ∧ P.trace.re ≤ r ∧
      ((1-P)*avg p F).trace.re ≤ d := by
  obtain ⟨ζ,_,a,q,v,b,s,k,j⟩ := g
  obtain ⟨P,o,l,c,u⟩ := join_classes univ (retain q F)
    (fun z => avg_psd (s.fibre z) h) (fun z => avg_mass (s.fibre z) t)
  rw [card_univ] at c
  refine ⟨P,o,l,c.trans (by exact_mod_cast b),?_⟩
  rw [← s.average F,tr_mul_avg]
  unfold softness at j
  rw [s.sum (fun i => ((1-F i)*F i).trace.re),← sum_add_distrib] at j
  refine le_trans (sum_le_sum fun z hz => ?_) j
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ((u z hz).trans ?_) (s.coarse.pos z)
  unfold retain
  rw [purity_split (s.fibre z) t]
  exact add_le_add le_rfl ((k z).bound (s.fibre z) (fun i => (h i).1))

variable {n : ℕ} {U : FieldM ι (Fin n)} {w : ℕ → ℝ}

theorem group_trial (s : PositiveCuts U) (g : GroupCost (probability U) (posterior U) r d)
    (h : r ≤ n) (z : 0 < ∑' i, w i)
    (f : avg (probability U) (posterior U) = diagLaw n (fun i => w i / (∑' j, w j))) :
    TrialLoss w r d := by
  obtain ⟨P,o,l,c,u⟩ := g.effect s.states s.unit
  refine ⟨_,n,diagonal_budget o l c,h,?_⟩
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re,avg_mass s.law s.unit,f,diag_pair] at u
  simp only [← mul_div_assoc,← sum_div] at u
  exact (le_div_iff₀ z).mp (by linarith only [u])

#print axioms join_classes
#print axioms GroupCost.effect
#print axioms group_trial

end YMCS.Five.Exterior.Slab.Integrated
