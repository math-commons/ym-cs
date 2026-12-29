import StripTurnsMatrix
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I] [DecidableEq I]

variable {R : ℕ} {s a b p q : ℝ}
variable (W : Boxes R)

def Boxes.tested (s a b x : ℝ) (A : Mat (W.heat a b).J) :=
  ∃ k : ℕ, 0 < k ∧ (s-1)*R=k ∧ x ≤ ‖(A * (W.heat a b).T^k).trace‖

/-- Five families of occupied matrices. Their trace readings are
unnormalized. The empty transfer is determined just by the spectators. -/
def Boxes.word (s a b y z : ℝ) :=
  ∃ A, W.tested s a b y A ∧ ∀ i : ℕ, 0 < i →
    ∃ B, W.tested a (side i) b (sewn A i) B ∧ ∀ j : ℕ, 0 < j →
      ∃ D, W.tested b (side i) (side j) (sewn B j) D ∧ Turn D i j z

variable {W}
theorem Boxes.word.single (h : Mesh R s) (l : Mesh R a) (r : Mesh R b)
    (g : 2 ≤ b) (e : b ≤ a) (f : a ≤ s)
    (d : W.word s a b (exp p*W.Z s a b) (q*W.Z 2 2 2)) :
    Nonempty (Single W.grid p q) := by
  obtain ⟨A,readA,u⟩ := d
  obtain ⟨first,v⟩ := trial (A := A) (p := p) readA h l r (g.trans (e.trans f))
  refine ⟨⟨s,a,b,g,e,f,first,?_⟩⟩
  intro m x t
  obtain ⟨i,k,rfl,d₁⟩ := v m x t
  obtain ⟨B,readB,w⟩ := u i k
  have t₁ : Mesh R (side i) := even_mesh _ k
  have rB : W.Reads a (side i) b (exp x) B := by
    change W.tested a (side i) b (exp x*W.Z a (side i) b) B
    rwa [W.swap _ _ _ l t₁ r,d₁]
  obtain ⟨second,v₂⟩ := trial rB l t₁ r (g.trans e)
  refine ⟨second,?_⟩
  intro n y t
  obtain ⟨j,u',rfl,d₂⟩ := v₂ n y t
  obtain ⟨D,readD,z⟩ := w j u'
  have t₂ : Mesh R (side j) := even_mesh _ u'
  apply last (A := D) r k u' _ z
  change W.tested b (side i) (side j) (exp y*W.Z b (side i) (side j)) D
  rw [← W.cycle _ _ _ t₁ t₂ r,W.swap _ _ _ t₁ t₂ r,d₂]
  exact readD

end Cut
end
end YMCS.StripPrice
