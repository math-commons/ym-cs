import MarginLength

/-!
# Continuation using only an open band of well separated configurations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.Unpaired
open Shell.LocalPhase hiding pitch
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

variable {δ r u v t ρ : ℝ}

variable {c : ℝ}


def ClearBox (k : ℤ) (P : Fin n → Label) (c δ u v b : ℝ) :=
  ∀ X ∈ separated n, ClearAt X δ → (∀ d, c < X.1 d) →
    X.1 0 < u → X.1 1 < v → X.1 2 < b → LocalValue k P X

theorem ClearBox.spread (a : ClearBox k P c δ u v b)
    (s : SliceControl k) (l : 1 ≤ n) (p : 0 < δ) (e : c < b)
    (h : X ∈ separated n) (z : ClearAt X δ) (y : ∀ d, c < X.1 d)
    (x : X.1 0 < u) (w : X.1 1 < v)
    (g : ∀ i, stamp X i + δ < b) : LocalValue k P X := by
  by_cases d : X.1 2 < b
  · exact a X h z y x w d
  have f : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,l⟩,mem_univ _⟩
  obtain ⟨i,_,m⟩ := exists_max_image univ (stamp X) f
  let B := max c (stamp X i + δ)
  obtain ⟨q,r,t⟩ := exists_between (show B < b from max_lt e (g i))
  have o (j : Fin n) : stamp X j + δ ≤ B :=
    (add_le_add_left (m j (mem_univ _)) _).trans (le_max_right _ _)
  have j : 0 < B := lt_of_lt_of_le (add_pos_of_nonneg_of_pos (stamp_nn h.1 i) p) (o i)
  have u₀ : ∀ i, stamp X i < q := fun i => (lt_add_of_pos_right _ p).trans ((o i).trans_lt r)
  have v₀ := retime_separated h (j.trans r) u₀
  obtain ⟨R,P₀,S⟩ := choose_split v₀.1
  let ρ := min R ((q-B)/4)
  have T : 0 < ρ := lt_min P₀ (by linarith only [r])
  have U : ρ ≤ R := min_le_left _ _
  have H₀ : IsSplit (retime X q) ρ := by
    constructor
    · intro t b
      linarith only [U,S.1 t b]
    intro t b u w y
    linarith only [U,S.2 t b u w y]
  have A₀ : ShortValues k P (retime X q) (q-2*ρ) (2*ρ) := by
    intro v hv bv
    have k₀ : B < q-2*ρ+v := by
      linarith only [hv,r,show ρ ≤ (q-B)/4 from min_le_right _ _]
    have j₀ := j.trans k₀
    have g₀ (i) := (o i).trans_lt k₀
    rw [retime_again h.1 (j.trans r) u₀]
    refine a _ (retime_separated h j₀ (fun i => (lt_add_of_pos_right _ p).trans (g₀ i)))
      (z.shorten h j₀ g₀) ?_ x w (show q-2*ρ+v < b by linarith only [t,bv])
    intro i
    by_cases e : i = 2
    · subst i
      exact (show c ≤ B from le_max_left _ _).trans_lt k₀
    simpa only [retime,if_neg e] using y i
  let H := approach (fieldNode (R:=1)) (retime (retime X q) (X.1 2))
  have b₀ : retime (retime X q) (X.1 2) = X := by
    rw [retime_again h.1 (j.trans r) u₀,retime_same h.1]
  haveI : H.NeBot := field_samples one_pos _ (b₀.symm ▸ h : retime (retime X q) (X.1 2) ∈ separated n)
  let M : Marks (Observation.grid : Observation 1 n → Mesh 1) n :=
    ⟨Observation.node,Observation.turns⟩
  have Q : LocalValue k P (retime (retime X q) (X.1 2)) :=
    local_extension (H:=H) s v₀ l T H₀ (t.le.trans (le_of_not_gt d)) A₀ (y:=M) tendsto_id
  rwa [b₀] at Q

lemma ClearBox.grow (a : ClearBox k P c δ u v b)
    (s : SliceControl k) (l : 1 ≤ n) (p : 0 < δ) (e : c < b)
    (r : δ < pitch n * b / 2) (t : 0 < b) :
    ClearBox k P c δ u v ((1+pitch n/2)*b) := by
  intro X h z w y q d
  obtain ⟨f,g⟩ := vacant_interval le_rfl (fun i => X.2 i 2)
  let D : Axis → ℝ := Pi.single 2 f
  apply LocalValue.translate (d:=D) _ h.1
  apply a.spread s l p e (translate_live h D) (z.translate D) w y q
  intro i
  have m : phaseOf (translateData X D) i < 1-pitch n := by
    simpa only [phaseOf,translateData,D,Pi.single_eq_same] using g i
  have j := mul_lt_mul_of_pos_right m (h.1 2)
  have b' : 0 ≤ 1-pitch n := (Int.fract_nonneg _).trans m.le
  have a' := mul_le_mul_of_nonneg_left d.le b'
  change phaseOf (translateData X D) i * X.1 2 + δ < b
  nlinarith only [a',j,r,mul_nonneg (sq_nonneg (pitch n)) t.le]

lemma ClearBox.turn (a : ClearBox k (backLabel ∘ P) c δ u v b)
    (s : SliceControl k) (l : 1 ≤ n) (p : 0 < δ) (e : c < b)
    (r : δ < pitch n * b / 2) (t : 0 < b) (d : ℝ) :
    ClearBox k P c δ d u v := by
  have i := pitch_pos n
  have v₀ : 1 < 1+pitch n/2 := lt_add_of_pos_right _ (by positivity)
  have w (m : ℕ) : ClearBox k (backLabel ∘ P) c δ u v ((1+pitch n/2)^m*b) := by
    induction m with
    | zero => simpa using a
    | succ m ih =>
      rw [pow_succ',mul_assoc]
      have y : b ≤ (1+pitch n/2)^m*b := le_mul_of_one_le_left t.le (one_le_pow₀ v₀.le)
      exact ih.grow s l p (e.trans_le y)
        (r.trans_le (by gcongr)) (t.trans_le y)
  obtain ⟨m,g⟩ := ((tendsto_pow_atTop_atTop_of_one_lt v₀).atTop_mul_const t |>.eventually
    (eventually_gt_atTop d)).exists
  intro X h z y f j q
  exact (w m (rotateData X) (rotate_separated h) z.rotate (fun i => y (cyc i))
    j q (f.trans g)).turn

theorem single_clear (s : SliceControl k) (l : 1 ≤ n)
    (a : ClearBox k (backLabel ∘ (backLabel ∘ (backLabel ∘ P))) c δ b b b)
    (p : 0 < δ) (e : c < b) (r : δ < pitch n * b / 2) (t : 0 < b)
    (h : X ∈ separated n) (z : ClearAt X δ) (y : ∀ d, c < X.1 d) : LocalValue k P X := by
  have a₁ := a.turn s l p e r t (X.1 2 + 1)
  have a₂ := a₁.turn s l p e r t (X.1 1 + 1)
  have a₃ := a₂.turn s l p e r t (X.1 0 + 1)
  exact a₃ X h z y (lt_add_one _) (lt_add_one _) (lt_add_one _)

#print axioms ClearBox.spread
#print axioms ClearBox.grow
#print axioms ClearBox.turn
#print axioms single_clear

end YMCS.Marked.XJ.Match.Compatible
