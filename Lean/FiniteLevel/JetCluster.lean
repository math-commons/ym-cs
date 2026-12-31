import JetHistory
/-!
# Two-clover cluster expansion with a quadratic remainder

The sum runs over all the RG steps and refers to the joint alphabets
of those very steps. The assertion estimates a complex expectation.
No cancellation is invoked between the omitted terms or between scales.
-/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace YMCS.Marked.XJ.Match.Compatible.Cluster.History
open PairStep PairStep.Inherited PairStep.Inherited.Transport
variable {k : ℤ} {p : Controls} {z : ℝ} {start : Sample} (h : History k p z start)

def increment (i : Fin (h.n+1)) := (h.A i).change + (h.T i).value

theorem transfer (hz : 0 < z) :
    ‖start.read - ∑ i, h.increment i‖ ≤ p.rough * z^3 := by
  have e : ∑ i : Fin (h.n+1), ((h.A i).incoming (h.v i).I - (h.v i).exit) =
      start.read - (h.path (h.n+1)).read := by
    have f (i : Fin (h.n+1)) :
        (h.A i).incoming (h.v i).I - (h.v i).exit =
          (h.path i).read - (h.path (i.val+1)).read := by
      rw [h.input i,h.output i]
      rfl
    simp_rw [f]
    rw [Fin.sum_univ_eq_sum_range (fun j => (h.path j).read - (h.path (j+1)).read),
      sum_range_sub' (fun j => (h.path j).read),h.first]
  have q := (norm_sum_le _ _).trans (leakage h.physical hz p.hu p.he h.caps)
  rw [Finset.sum_sub_distrib,e] at q
  have b := h.terminal_price hz.le
  rw [Controls.rough,add_mul]
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add q b))
  congr 1
  unfold increment
  abel

/-- Prefix sums at other orders can be read from the same two arrays. -/
def prefixSum (L H : Fin (h.n+1) → ℕ → ℂ) (r : ℕ) :=
  ∑ i, (H i (2*(1+r)) + L i (2*(2+r)))

theorem all_orders (hz : 0 < z) :
    ∃ L H : Fin (h.n+1) → ℕ → ℂ, (∀ i, (h.A i).Common (L i) (H i)) ∧
      ∀ r : ℕ, r ≤ 2 →
        ‖start.read - h.prefixSum L H r‖ ≤
          (PairStep.budget p.c p.K p.δ r + Inherited.budget p.c p.B p.δ r) * z^r +
            p.rough*z^3 := by
  obtain ⟨L,w,t⟩ := PairStep.multiscale h.physical p.hd p.hc hz.le
  obtain ⟨H,d,f⟩ := Inherited.multiscale h.physical h.inherited p.hd p.hc hz.le p.hb w
  refine ⟨L,H,d,fun r hr => ?_⟩
  rw [add_mul,add_comm _ (p.rough*_)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i, h.increment i) _).trans
    (add_le_add (h.transfer hz) ?_)
  have l := (norm_sum_le _ _).trans (t r (by omega))
  have u := (norm_sum_le _ _).trans (f r hr)
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add l u))
  rw [prefixSum,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp only [increment,Finset.sum_add_distrib]
  congr 1
  abel

theorem quadratic (hz : 0 < z) :
    ∃ L H : Fin (h.n+1) → ℕ → ℂ, (∀ i, (h.A i).Common (L i) (H i)) ∧
      ‖start.read - (∑ i, (H i 6 + L i 8))‖ ≤ p.high * z^2 + p.rough * z^3 := by
  obtain ⟨L,H,r,b⟩ := h.all_orders hz
  exact ⟨L,H,r,b 2 le_rfl⟩

#print axioms transfer
#print axioms all_orders
#print axioms quadratic
end YMCS.Marked.XJ.Match.Compatible.Cluster.History
end
