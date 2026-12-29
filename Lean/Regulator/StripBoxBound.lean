import StripRealize
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I] [DecidableEq I]

variable {R : ℕ} {s a b p q : ℝ}
variable (W : Boxes R)

/-- A scalar certificate involving only exact finite traces at
integer lattice lengths. No logs of zero enter the zero-test case. -/
def Realization (R : ℕ) (h d x y z : ℝ) :=
  ∃ (W : Boxes R) (s a b : ℝ), Mesh R s ∧ Mesh R a ∧ Mesh R b ∧
    2 ≤ b ∧ b ≤ a ∧ a ≤ s ∧
    W.Z 1 2 2 = h ∧ W.Z 2 2 2 = d ∧ W.Z s a b = x ∧
    (0 < y → W.word s a b y z)

theorem realize {h d x y z : ℝ} (a : 0 ≤ y) (b : 0 ≤ z)
    (e : Realization R h d x y z) :
    Transfer (2*log h-log d) (y/x) (z/d) := by
  obtain ⟨W,s,t,u,i,j,k,g,f,r,rfl,rfl,rfl,w⟩ := e
  have c : Mesh R 2 := W.grid.two
  have q := W.pos 2 2 2 c c c
  have l := W.pos s t u i j k
  rcases a.eq_or_lt with p|p
  · exact Or.inl ⟨by rw [← p,zero_div],div_nonneg b q.le⟩
  refine Or.inr ⟨W.grid,log (y/W.Z s t u),exp_log (div_pos p l),
    Boxes.word.single (W := W) i j k g f r ?_⟩
  rw [exp_log (div_pos p l),div_mul_cancel₀ _ l.ne',div_mul_cancel₀ _ q.ne']
  exact w p

end Cut
end
end YMCS.StripPrice
