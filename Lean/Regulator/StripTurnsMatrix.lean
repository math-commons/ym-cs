import StripRoundMatrix
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I] [DecidableEq I]

variable {R : ℕ} {s a b p q : ℝ}
variable (W : Boxes R)

/-- Reading the same alternating array along each transverse axis.
The last entry only uses domination by one of the eight factors. -/
def Turn {I : Type} [Fintype I] [DecidableEq I] (A : Mat I) (i j : ℕ) (r : ℝ) :=
  ∃ (B C : Heat) (Y : Mat B.J) (Z : Mat C.J),
    sewn A 1 = sewn Y j ∧ sewn Y 1 = sewn Z i ∧ sewn Z 1 ≤ r

lemma collapse {A : Mat I} {j : ℕ} (h : 0 < j) (e : exp (2*p) = sewn A j) :
    Nonempty (Collapse (side j) (2*p/side j) (log (sewn A 1)/2)) := by
  have z : A ≠ 0 := by
    rintro rfl
    have a := exp_pos (2*p)
    rw [e] at a
    simp [sewn,zero_pow h.ne'] at a
  refine ⟨⟨_,(modes A).logs (1/2),?_,sewn_norm (sewn_pos z _) (by decide : 0 < 1)
    (by norm_num)⟩⟩
  have w := sewn_norm (sewn_pos z j) h (show side j = 2*j from rfl)
  rwa [← e,log_exp] at w

variable {W} {i j : ℕ} {A : Mat (W.heat (side i) (side j)).J}
theorem last (h : Mesh R s) (l : 0 < i) (r : 0 < j)
    (w : W.Reads s (side i) (side j) (exp p) A)
    (d : Turn A i j (q * W.Z 2 2 2)) :
    Nonempty (Last W.grid s (side i) (side j) p q) := by
  have m : Mesh R (side i) := even_mesh _ l
  have n : Mesh R (side j) := even_mesh _ r
  obtain ⟨u,⟨v⟩⟩ := w.data h m n
  obtain ⟨B,C,Y,Z,x,y,z⟩ := d
  have step {I : Type} [Fintype I] [DecidableEq I] {D : Mat I}
      (a : 0 < sewn D 1) : exp (2*(log (sewn D 1)/2)) = sewn D 1 := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log a]
  obtain ⟨e⟩ := collapse r ((step (sewn_pos u 1)).trans x)
  have ny : Y ≠ 0 := by
    rintro rfl
    have f := sewn_pos u 1
    rw [x] at f
    simp [sewn,zero_pow r.ne'] at f
  obtain ⟨g⟩ := collapse l ((step (sewn_pos ny 1)).trans y)
  have nz : Z ≠ 0 := by
    rintro rfl
    have f := sewn_pos ny 1
    rw [y] at f
    simp [sewn,zero_pow l.ne'] at f
  refine ⟨⟨h,m,n,_,_,v,_,_,_,sewn_norm (sewn_pos u 1) (by decide : 0 < 1)
    (by norm_num),e,g,?_⟩⟩
  have a : Mesh R 2 := W.grid.two
  have b : 8*W.grid.pressure 2 2 2 = log (W.Z 2 2 2) := by
    change 8 * W.P 2 2 2 = _
    rw [← W.den a a a]; ring
  rwa [b,exp_sub,step (sewn_pos nz 1),exp_log (W.pos _ _ _ a a a),div_le_iff₀ (W.pos _ _ _ a a a)]

end Cut
end
end YMCS.StripPrice
