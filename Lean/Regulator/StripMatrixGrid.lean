import StripBoxes
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I] [DecidableEq I]

variable {R : ℕ} {s a b p q : ℝ}
variable (W : Boxes R)

def Boxes.grid : ThermalGrid W.surplus where
  allowed := Mesh R
  one := ⟨le_rfl,R,one_mul _⟩
  two := ⟨by norm_num,2*R,by push_cast; rfl⟩
  pressure := W.P
  swap s a b i j k := by rw [Boxes.P,Boxes.P,W.swap s a b i j k,mul_comm s a]
  cycle s a b i j k := by
    rw [Boxes.P,Boxes.P,W.cycle s a b i j k,show s*a*b=b*s*a by ring]
  I a b := Live (frame (W.heat a b).positive).e
  logs a b := (frame (W.heat a b).positive).logs R
  spectrum s a b i j k := by
    obtain ⟨n,d⟩ := i.2
    have g : 0 < n := by
      have e : (0:ℝ) < s*R := mul_pos (by linarith [i.1]) (Nat.cast_pos.mpr W.width)
      rw [d] at e
      exact_mod_cast e
    apply (frame (W.heat a b).positive).norm g d
    rw [W.read s a b i j k n d,W.den i j k,exp_log (W.pos s a b i j k)]
  heat := by unfold Boxes.P Boxes.surplus; ring

/-- The empty part of a tested cycle may have an arbitrary integral
length. Its matrix is exactly the one defining the empty heat trace. -/
def Boxes.Reads (s a b p : ℝ) (A : Mat (W.heat a b).J) :=
  ∃ k : ℕ, 0 < k ∧ (s-1)*R=k ∧ p*W.Z s a b ≤ ‖(A * (W.heat a b).T^k).trace‖

variable {W} {A : Mat (W.heat a b).J} {v : ℝ}

lemma Boxes.Reads.data (r : W.Reads s a b (exp v) A)
    (hs : Mesh R s) (ha : Mesh R a) (hb : Mesh R b) :
    A ≠ 0 ∧ Nonempty (StripTrace (W.grid.logs a b) ((modes A).logs (1/2)) s
      (v+s*(a*b*W.grid.pressure s a b))) := by
  obtain ⟨k,h,e,w⟩ := r
  have z := W.pos _ _ _ hs ha hb
  refine ⟨?_, cut_trace (frame (W.heat a b).positive) (modes A) h e ?_⟩
  · rintro rfl
    simpa using (mul_pos (exp_pos _) z).trans_le w
  · change exp (v+s*(a*b*W.P s a b)) ≤ _
    rwa [W.den hs ha hb,exp_add,exp_log z]

end Cut
end
end YMCS.StripPrice
