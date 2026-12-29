import GibbsTestRadius
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Conditioning Function
variable {I J E : Type} [DecidableEq I] [NormedAddCommGroup E] {R b N : ℝ}
    {P h : (I → E) → ℝ} {H : I → I → ℝ} {a : I → ℝ}

variable {proj : I → J}


variable [Fintype I] [DecidableEq J]

def bundle (proj : I → J) (a : I → ℝ) (j : J) :=
  ∑ i ∈ univ.filter (fun i => proj i = j), a i

def foldedH (proj : I → J) (H : I → I → ℝ) (i j : J) :=
  bundle proj (fun k => bundle proj (H k) j) i / 2

omit [DecidableEq I] in
lemma bundle_nonneg (proj : I → J) (p : ∀ i, 0 ≤ a i) (j : J) :
    0 ≤ bundle proj a j := sum_nonneg fun i _ => p i

omit [DecidableEq I] in
lemma bundle_total [Fintype J] (proj : I → J) (a : I → ℝ) :
    ∑ j, bundle proj a j = ∑ i, a i := sum_fiberwise univ proj a

omit [DecidableEq I] in
lemma Pairing.bundle (s : Pairing proj) (a : I → ℝ) (i : I) :
    Gibbs.bundle proj a (proj i) = a i + a (s.swap i) := by
  have z : univ.filter (fun k => proj k = proj i) = {i,s.swap i} := by
    ext k
    simp only [mem_filter,mem_univ,true_and,s.fiber,mem_insert,mem_singleton]
  rw [Gibbs.bundle,z,sum_pair (s.other i).symm]

lemma Pairing.trace (s : Pairing proj) (l : Lip R h a) :
    Lip R (traceTest proj h) (Gibbs.bundle proj a) := by
  intro y hy j z hz
  obtain ⟨i,rfl⟩ := s.onto j
  have hx := pull_in hy proj
  have r := l _ hx i z hz
  have w := l _ (inside hx i hz) (s.swap i) z hz
  rw [update_of_ne (s.other i),show pull proj y (s.swap i) = y (proj i) by simp [pull,s.same]] at w
  rw [traceTest,traceTest,s.both,s.bundle,add_comm,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add w r)

omit [DecidableEq I] in
lemma Pairing.row [Fintype J] (s : Pairing proj) (r : ∀ i, ∑ j, H i j ≤ 1/1024) (j : J) :
    ∑ k, foldedH proj H j k ≤ 1/1024 := by
  obtain ⟨i,rfl⟩ := s.onto j
  simp_rw [foldedH,s.bundle,← sum_div,sum_add_distrib,bundle_total]
  linarith only [r i,r (s.swap i)]

end YMCS.Gibbs
end
