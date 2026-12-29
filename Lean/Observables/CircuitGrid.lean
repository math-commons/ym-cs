import CircuitPositive

/-!
# Passing a known transverse value to the aligned position without divisibility
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

theorem Rank.extend (a : Rank m f) {z : ℂ}
    (v : ∀ n, 0 < n → n ≤ m+1 → f n = z) (n : ℕ) (b : 0 < n) : f n = z := by
  obtain ⟨_,t,y⟩ := a.step 1
  have w := y.propagate t (fun k u l => by
    simp [Circuit.step,v _ (by omega : 0 < k+1) (by omega),v k u (by omega)])
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  clear b
  induction j with
  | zero => exact v 1 one_pos (by omega)
  | succ j ih =>
    have h := w (j+1) (by omega)
    simp only [Circuit.step,Complex.ofReal_one,one_mul,sub_eq_zero] at h
    exact h.trans ih

def Steady (m p : ℕ) (f : ℕ → ℂ) :=
  Rank (m^2+1) f ∧ Function.Periodic f p ∧
    ∃ (z : Fin m × Fin m → ℝ), (∀ j, 0 ≤ z j) ∧ Expansion univ z (2*(m^2+1)) f

lemma Steady.fixed (a : Steady m p f) (b : 0 < p) (n : ℕ) : f n = f 0 := by
  obtain ⟨r,e,z,v,y⟩ := a
  exact periodic_rigidity y (fun i _ => v i) r e b (by simp only [card_univ,Fintype.card_prod,Fintype.card_fin,sq];omega) n

theorem grid (H : ℕ → ℕ → ℂ) (u : 0 < p)
    (a : ∀ j, 0 < j → j ≤ m^2+1+1 → Steady m p (H j))
    (b : Rank (m^2+1) (fun i => H i n))
    {v : ℂ} (x : ∀ j, 0 < j → j ≤ m^2+1+1 → H j 0 = v) :
    H (m^2+1+2) n = v :=
  b.extend (fun j p w => ((a j p w).fixed u n).trans (x j p w)) _ (by omega)

#print axioms Rank.extend
#print axioms Steady.fixed
#print axioms grid

end YMCS.Marked.Corner.Circuit
