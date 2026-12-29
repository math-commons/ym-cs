import GaugeLattice
import LatticePaths
import Mathlib.Analysis.CStarAlgebra.Matrix
open Matrix YMCS.LatticePaths
open scoped Matrix.Norms.L2Operator
namespace YMCS.Torus
noncomputable section

/-! Bridge the signed path estimate to the very same positive oriented
faces as the regulator. All matrix distances are operator norms. -/

def asUnitary (g : SU) : unitary Block :=
  ⟨g.val,(mem_specialUnitaryGroup_iff.mp g.property).1⟩

def op : InvariantDistance SU where
  d g h := ‖g.val-h.val‖
  zero a := by simp
  triangle a b c := norm_sub_le_norm_sub_add_norm_sub _ _ _
  left a b c := by
    change ‖a.val*b.val-a.val*c.val‖ = _
    rw [← mul_sub]
    exact CStarRing.norm_coe_unitary_mul (asUnitary a) _
  right a b c := by
    change ‖b.val*a.val-c.val*a.val‖ = _
    rw [← sub_mul]
    exact CStarRing.norm_mul_coe_unitary _ (asUnitary a)

lemma trace_scalar (g : SU) : (g⁻¹).val + g.val = g.val.trace.re • (1 : Block) := by
  have c : (g.val.trace.re : ℂ) = g.val.trace := Complex.conj_eq_iff_re.mp (real_trace g)
  rw [← Complex.coe_smul, c, inv_adjugate, adjugate_fin_two, trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [one_apply,smul_eq_mul,add_comm]

theorem wilson_norm (g : SU) : ‖g.val-1‖^2 = 2*(1 - g.val.trace.re/2) := by
  have e : star (g.val-1) * (g.val-1) = (2-g.val.trace.re) • (1 : Block) := by
    rw [star_sub,star_one,show star g.val = (g⁻¹).val from rfl,
      sub_mul,mul_sub,inv_mul,mul_one,one_mul,sub_smul,← trace_scalar,two_smul]
    abel
  rw [sq,← CStarRing.norm_star_mul_self,e,norm_smul,norm_one,mul_one,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (trace_le g))]
  ring

variable {N : Shape} (U : Field N)
abbrev Dir := Axis × Bool
def links : Links (Site N) Dir SU where
  shift a := if a.2 then -Pi.single a.1 1 else Pi.single a.1 1
  rev a := (a.1,!a.2)
  invol := by rintro ⟨i,b⟩; simp
  distinct := by rintro ⟨i,b⟩; cases b <;> simp
  opposite := by rintro ⟨i,b⟩; cases b <;> simp
  U x a := if a.2 then (U (x-Pi.single a.1 1,a.1))⁻¹ else U (x,a.1)
  inverse := by rintro x ⟨i,b⟩; cases b <;> simp [sub_eq_add_neg]

lemma forward_face (x : Site N) (i j : Axis) :
    (links U).plaquette op x (i,false) (j,false) = ‖(face U x i j).val-1‖ := by
  change op.d (U (x,i) * U (step x i,j)) (U (x,j) * U (step x j,i)) =
    op.d (face U x i j) 1
  rw [← op.right ((U (x,j) * U (step x j,i))⁻¹),mul_inv_cancel,
    _root_.mul_inv_rev,← mul_assoc]
  rfl

lemma exchange (x : Site N) (a b : Dir) :
    (links U).plaquette op x a b = (links U).plaquette op x b a :=
  norm_sub_rev _ _

def near (x : Site N) (m : ℕ) (ε : ℝ) :=
  ∀ w : List Dir, w.length < m → ∀ i j : Axis,
    ‖(face U ((links U).endAt x w) i j).val-1‖ ≤ ε

lemma extend (x : Site N) (w : List Dir) (a : Dir) :
    (links U).endAt x w - (links U).shift a =
    (links U).endAt x (w ++ [(links U).rev a]) := by
  simp [Links.endAt,Links.opposite,sub_eq_add_neg,add_assoc]

theorem local_squares (x : Site N) (m : ℕ) {ε : ℝ} (h : near U x (m+2) ε) :
    (links U).localBound op x m ε := by
  rintro w hw ⟨i,s⟩ ⟨j,t⟩
  have r (a : Axis) : (a,true) = (links U).rev (a,false) := rfl
  cases s <;> cases t
  · rw [forward_face]
    exact h _ (by omega) _ _
  · rw [exchange,r j,Links.flip,extend,forward_face]
    exact h _ (by simp; omega) _ _
  · rw [r i,Links.flip,extend,forward_face]
    exact h _ (by simp; omega) _ _
  · rw [r i,Links.flip,extend,r j,Links.flip,extend,forward_face]
    exact h _ (by simp; omega) _ _

/-- Two lifted paths with the same endpoints. The factor 2 is for the
Wilson convention 1 - Re tr / 2. The hypothesis only probes faces
in a neighborhood of the starting site. -/
theorem comparison (x : Site N) (p q : List Dir) {E : ℝ} (he : 0 ≤ E)
    (same : (links U).endAt x p = (links U).endAt x q)
    (closed : (links U).balanced (p ++ (links U).backward q))
    (control : ∀ w : List Dir, w.length < p.length + q.length + 2 → ∀ i : Axis,
      1 - (face U ((links U).endAt x w) (i+1) (i+2)).val.trace.re / 2 ≤ E) :
    ‖((links U).along x p).val-((links U).along x q).val‖^2 ≤
      ((p.length:ℝ)+q.length)^4 * (2*E) := by
  have hp : near U x (p.length + q.length + 2) (Real.sqrt (2*E)) := by
    intro w hw i j
    have f (a : Axis) :
        ‖(face U ((links U).endAt x w) (a+1) (a+2)).val-1‖ ≤ Real.sqrt (2*E) := by
      apply Real.le_sqrt (norm_nonneg _) (by positivity) |>.mpr
      rw [wilson_norm]
      exact mul_le_mul_of_nonneg_left (control _ hw a) (by norm_num)
    have d (a : Axis) : ‖(face U ((links U).endAt x w) a a).val-1‖ ≤ Real.sqrt (2*E) := by
      simp only [← forward_face, Links.plaquette, op.zero]
      exact Real.sqrt_nonneg _
    have s (a b : Axis) {ε : ℝ}
        (t : ‖(face U ((links U).endAt x w) a b).val-1‖ ≤ ε) :
        ‖(face U ((links U).endAt x w) b a).val-1‖ ≤ ε := by
      rw [← forward_face,exchange,forward_face]
      exact t
    have pairs : ∀ i j : Axis, i=j ∨
        ∃ a : Axis, (i=a+1 ∧ j=a+2) ∨ (j=a+1 ∧ i=a+2) := by decide
    rcases pairs i j with rfl | ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact d _
    · exact f a
    · exact s _ _ (f a)
  have e := (links U).across op x p q (Real.sqrt_nonneg _) same closed
    (local_squares U x _ hp)
  have t := pow_le_pow_left₀ (show 0 ≤ op.d _ _ from norm_nonneg _) e 2
  rw [mul_pow, Real.sq_sqrt (by positivity),← pow_mul] at t
  exact t

end
end YMCS.Torus
