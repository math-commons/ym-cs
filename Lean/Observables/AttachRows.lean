import ActualMove
import TagMoment

/-!
# Adding auxiliary sites to the unmarked mode alphabet
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Rows
open YMCS.Vertices YMCS.CountableRows Real Torus Torus.Vacuum
variable {ι α η Y : Type} {n : ℕ}
variable (V : Input ι α Colour.Triple ℂ) (W : Input ι η Colour.Triple ℂ)
    (g : η → Fin n) (P : Parameters)

structure Spare (P : Parameters) : Prop where
  step : 6*P.t < P.u
  ball : 6*(P.C*P.δ/P.r) ≤ 1/4

def twice (s : Spare P) : Parameters where
  t := P.t
  r := P.r
  u := max (P.u/2) (P.δ/1048576)
  δ := P.δ
  C := 2*P.C
  tp := P.tp
  rp := P.rp
  tu := le_max_of_le_left (by linarith [s.step,P.tp])
  td := P.td
  hc := by linarith [P.hc]
  tiny := by
    rcases le_total (P.δ/1048576) (P.u/2) with h|h
    · rw [max_eq_left h]
      convert P.tiny using 1
      ring
    · rw [max_eq_right h]
      have a := s.ball
      field_simp [P.rp] at a ⊢
      nlinarith [P.rp]
  ball := by rw [mul_assoc, mul_div_assoc]; linarith [s.ball]

lemma still_open (s : Spare P) : (twice P s).t < (twice P s).u := by
  change P.t < max (P.u / 2) _
  exact lt_max_of_lt_left (by linarith [s.step,P.tp])

def left : ι ↪ ι ⊕ Fin n := ⟨Sum.inl,Sum.inl_injective⟩

def right : Fin n ↪ ι ⊕ Fin n := ⟨Sum.inr,Sum.inr_injective⟩

def attach : Input (ι ⊕ Fin n) (α ⊕ η) Colour.Triple ℂ where
  S := Sum.elim (fun a => (V.S a).map left)
    (fun a => insert (right (g a)) ((W.S a).map left))
  p := Sum.elim V.p W.p
  pos := by rintro (a | a); exact V.pos a; exact W.pos a
  d := Sum.elim V.d W.d
  extra := by rintro (a | a); exact V.extra a; exact W.extra a
  loc := by rintro (a | a); exact left ∘ V.loc a; exact left ∘ W.loc a
  incl := by
    rintro (a | a) j
    · exact mem_map_of_mem _ (V.incl a j)
    · exact mem_insert_of_mem (mem_map_of_mem _ (W.incl a j))
  coord := by rintro (a | a); exact V.coord a; exact W.coord a
  meas := by rintro (a | a); exact V.meas a; exact W.meas a
  odd := by rintro (a | a); exact V.odd a; exact W.odd a
  unit := by rintro (a | a); exact V.unit a; exact W.unit a
  coeff := Sum.elim V.coeff W.coeff

def idTag : α ⊕ η → Option (Fin n) := Sum.elim (fun _ => none) (some ∘ g)

lemma skip (F : Finset ι) (i : Fin n) : right i ∉ F.map left := by
  simp [left,right]

theorem support : TagMoment.Support (attach V W g) right (idTag g) := by
  rintro (a | a) i
  · simp [attach,idTag,left,right]
  · simp [attach,idTag,left,right,eq_comm]

def Small (W : Input ι η Colour.Triple ℂ) (P : Parameters) : Prop :=
  ∀ F : Finset η, (∑ a ∈ F, exp (8*((W.S a).card+1:ℝ))*W.charge P a) ≤ P.C

lemma attach_row [LinearOrder ι] [LinearOrder (ι ⊕ Fin n)] (s : Spare P)
    (r : Row V P) (w : Small W P) : Row (attach V W g) (twice P s) := by
  intro F x
  have e := w F.toRight
  rw [sum_filter,← toLeft_disjSum_toRight (u := F),sum_disjSum]
  apply le_trans _ (show P.C + P.C ≤ (twice P s).C from by change _ ≤ 2*P.C; linarith)
  apply add_le_add
  · rcases x with i | j
    · have y := r F.toLeft i
      rw [sum_filter] at y
      simpa [attach,Input.charge,twice,left] using y
    · simpa [attach,Input.charge,twice,left] using (show 0 ≤ P.C by linarith [P.hc])
  · refine le_trans (sum_le_sum fun a _ => ?_) e
    simp only [attach,Input.charge,twice,Sum.elim_inr,card_insert_of_notMem (skip _ _),
      card_map,Nat.cast_add,Nat.cast_one]
    split
    · exact le_rfl
    · have := P.rp
      positivity


lemma uniform_disk (s : Spare P) :
    ((twice P s).t / (twice P s).u)^2 ≤ (1048576 * P.t / P.δ)^2 := by
  have a := P.tp.trans_le P.td
  have b : P.δ/1048576 ≤ (twice P s).u := le_max_right _ _
  have c : 0 < (twice P s).u := (twice P s).tp.trans_le (twice P s).tu
  apply pow_le_pow_left₀ (div_nonneg P.tp.le c.le)
  rw [div_le_div_iff₀ c a]
  change P.t * P.δ ≤ 1048576 * P.t * (twice P s).u
  nlinarith [mul_le_mul_of_nonneg_left b P.tp.le]

#print axioms still_open
#print axioms skip
#print axioms support
#print axioms attach_row
#print axioms uniform_disk

end YMCS.Marked.Rows
