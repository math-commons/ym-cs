import TileCompare
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}

open YMCS.TreeQuotient (segment rev)
variable {F : Field M} {i j : Axis} {x : Site M} {n m : ℕ}


abbrev Window (n : ℕ) := (Σ m : Fin n, Fin m.val → Dir) × Axis
def translate (F : Field M) (p : Window n) : Site M :=
  ((List.ofFn p.1.2).map (Torus.links F).shift).sum

lemma patch_nn [Fintype I] (U : Field M) (b : Site N → Site M) (v : I → Site M)
    (i : I → Axis) (x : Site N) : 0 ≤ patch U b v i x := by
  rw [patch,Finset.sum_apply]
  exact sum_nonneg fun _ _ => sqrt_nonneg _

lemma window_bound (U F : Field M) (b : Site N → Site M) (x : Site N)
    (p : List Dir) (h : p.length < n) (i : Axis) :
    op.d (U ((Torus.links F).endAt (b x) p,i)) 1 ≤
      2 * patch U b (translate (n := n) F) Prod.snd x := by
  let t : Window n := (⟨⟨p.length,h⟩,p.get⟩,i)
  have e : b x + translate F t = (Torus.links F).endAt (b x) p := by
    simp [translate,t,Links.endAt]
  let m := fun z : Window n => √(defect (U (b x+translate F z,z.2)))
  have z : m t ≤ patch U b (translate (n := n) F) Prod.snd x := by
    rw [patch,Finset.sum_apply]
    exact single_le_sum (f := m) (fun _ _ => sqrt_nonneg _) (mem_univ t)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2))
  unfold m
  rw [e]
  change op.d _ 1 ≤ 2*√(defect (U (_,i)))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (db _)]
  exact (wilson_norm _).trans_le (mul_le_mul_of_nonneg_right (by norm_num) (db _))

lemma window_near (U : Field M) (b : Site N → Site M) (x : Site N) (n : ℕ) :
    Torus.near U (b x) n (2 * patch (faces U) b (translate (n := n) U) Prod.snd x) := by
  intro w hw i j
  have o : ∀ i j : Axis, i=j ∨ ∃ a : Axis,
      (i=a+1 ∧ j=a+2) ∨ (j=a+1 ∧ i=a+2) := by decide
  rcases o i j with rfl | ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rw [← forward_face,Links.plaquette,op.zero]
    exact mul_nonneg (by norm_num) (patch_nn ..)
  · exact window_bound (faces U) U b x w hw a
  · rw [← forward_face,exchange,forward_face]
    exact window_bound (faces U) U b x w hw a

end
end YMCS.Torus.Squares
