import CircuitDifference

/-!
# Rigidity of a periodic sequence agreeing locally with a sum of real exponentials
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

def Expansion (S : Finset I) (z : I → ℝ) (N : ℕ) (f : ℕ → ℂ) :=
  ∃ b : I → ℂ, ∀ j, j < N → f (j+1) = ∑ i ∈ S, b i * (z i:ℂ)^j

variable {z : I → ℝ}

lemma Expansion.peel (a : Expansion S z (N+1) f) {i : I} (e : i ∈ S) :
    Expansion (S.erase i) z N (step (z i) f) := by
  obtain ⟨b,t⟩ := a
  refine ⟨fun j => b j*((z j:ℂ)-z i),fun j u => ?_⟩
  rw [step,t _ (by omega),t _ (by omega),sum_erase_eq_sub e]
  dsimp only
  rw [sub_self,mul_zero,zero_mul,
    sub_zero,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_succ]
  ring

lemma Expansion.shorten (a : Expansion S z N f) (b : n ≤ N) :
    Expansion S z n f := by
  obtain ⟨c,t⟩ := a
  exact ⟨c,fun j u => t _ (u.trans_le b)⟩

theorem Expansion.flat (a : Expansion S z N f) (v : ∀ i ∈ S, 0 ≤ z i)
    (r : Rank m f) (e : Function.Periodic f p) (b : 0 < p)
    (u : m + S.card ≤ N) : Flat f := by
  induction S using Finset.strongInductionOn generalizing N f with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,y⟩ := h
      have w : 0 < S.card := card_pos.mpr ⟨i,y⟩
      have k := a.shorten (by rw [card_erase_of_mem y];omega : (m+(S.erase i).card)+1 ≤ N)
      exact step_flat e b (v i y) (ih _ (erase_ssubset y) (k.peel y)
        (fun j t => v j (mem_of_mem_erase t)) (r.step _) (step_periodic e _) le_rfl)
    rw [not_nonempty_iff_eq_empty.mp h] at a
    obtain ⟨c,t⟩ := a
    have w := r.zero e b (fun n y q => by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero y.ne'
      rw [t _ (by omega),sum_empty])
    exact fun n => (w _).trans (w _).symm

theorem periodic_rigidity (a : Expansion S z N f) (v : ∀ i ∈ S, 0 ≤ z i)
    (r : Rank m f) (e : Function.Periodic f p) (b : 0 < p)
    (u : m + S.card ≤ N) : ∀ n, f n = f 0 :=
  (a.flat v r e b u).value

#print axioms Expansion.peel
#print axioms Expansion.shorten
#print axioms Expansion.flat
#print axioms periodic_rigidity

end YMCS.Marked.Corner.Circuit
