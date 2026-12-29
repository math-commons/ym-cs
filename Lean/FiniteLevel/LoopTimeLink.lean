import LoopTimeGram
/-!
# Link reflection fills the missing parity in the time-shifted Gram matrices
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

variable (C : ℕ → Spatial N) {r : ℕ} (e : (N 2).val = r+1+r+1)

lemma closed_fill {t : ℤ} (h : 0 ≤ t) (p : t+t < ((N 2).val:ℤ)) (U : Field N) :
    slice t (LinkRP.fill (Plane.early e U)) = slice t U := by
  have u := ZMod.val_intCast (n:=(N 2).val) t
  rw [Int.emod_eq_of_lt h (by omega)] at u
  have v : (t : Stamp N).val < r+1 := by omega
  funext a
  let x := Plane.join (N:=N) a.1 t
  have z : (x 2).val < r+1 := v
  change LinkRP.fill (Plane.early e U) (x,a.2.castSucc) = U (x,a.2.castSucc)
  simp only [LinkRP.fill,Fin.lastCases_castSucc,dif_pos z]
  change U (Plane.point e ((x 0,x 1),LinkRP.top r ⟨_,z⟩),a.2.castSucc) = U (x,a.2.castSucc)
  rw [LinkRP.point_at e x _ rfl]

lemma read_fill {w : Tape ℤ} (h : Front N w) (U : Field N) :
    read C w (LinkRP.fill (Plane.early e U)) = read C w U := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨p,b⟩ := h x List.mem_cons_self
    rw [read_cons,read_cons,ih (fun i q => h i (List.mem_cons_of_mem _ q))]
    exact congrArg (· * read C w U) (congrArg (C x.2).eval (closed_fill e p b U))

lemma link_mirror (t : Stamp N) (U : Field N) :
    slice t (LinkRP.reflectField U) = slice (-t-1) U := by
  funext a
  have b : a.2.castSucc ≠ 2 := (by decide : ∀ j : Fin 2, j.castSucc ≠ 2) a.2
  have h : LinkRP.reflectSite (Plane.join (N:=N) a.1 t) = Plane.join a.1 (-t-1) := by
    funext i
    fin_cases i
    · exact LinkRP.reflected_space _ (by decide)
    · exact LinkRP.reflected_space _ (by decide)
    · rfl
  rw [slice,LinkRP.space _ _ b,h]
  rfl

lemma read_link (w : Tape ℤ) (U : Field N) :
    read C w (LinkRP.reflectField U) = read C (move (-1) (reverse w)) U := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change _ = (insertion (C p.2) ((-p.1 + -1:ℤ):Stamp N)).fn U *
      read C (move (-1) (reverse w)) U
    rw [read_cons,ih,Int.cast_add,Int.cast_neg,Int.cast_neg,Int.cast_one,← sub_eq_add_neg]
    exact congrArg (· * read C (move (-1) (reverse w)) U)
      (congrArg (C p.2).eval (link_mirror _ U))

theorem shifted_form {β : ℝ} (l : ℕ) (a : EvenBox N) (b : 1 ≤ β)
    {ι : Type} [Fintype ι] (W : ι → Tape ℤ) (h : ∀ i, Front N (W i)) :
    LinkRP.formPositive (fun i j => pair β l C (W j) (move 1 (W i))) := by
  obtain ⟨n,t⟩ := a 2
  have u : (N 2).val = (n+1)+1+(n+1)+1 := by unfold endIndex at t; omega
  have k := LinkRP.link_form u (zero_le_one.trans b) l
    (fun i => read C (W i)) (fun j => read C (move (-1) (reverse (W j))))
    (fun _ => read_cont _ _) (fun _ => read_cont _ _)
    (fun i => read_fill _ _ (h i)) (fun i U => by rw [read_real,read_link])
  have z (i j) : pair β l C (W j) (move 1 (W i)) =
      expectation β l (fun U => read C (W i) U * read C (move (-1) (reverse (W j))) U) := by
    rw [pair,← moment_move β l C (-1),move_append,move_move,add_neg_cancel,
      move_zero,moment_comm,moment]
    exact congrArg _ (funext (read_append C _ _))
  simp_rw [z]
  exact k

#print axioms closed_fill
#print axioms read_fill
#print axioms link_mirror
#print axioms read_link
#print axioms shifted_form

end YMCS.Torus.WilsonLoop.Time
