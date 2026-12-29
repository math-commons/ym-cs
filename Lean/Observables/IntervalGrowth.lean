import IntervalShift
import IntervalPigeonhole

/-!
# Extend convergence in one direction, with no restriction on mark positions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}
variable {f g : ℝ → ℂ} {r d t : ℝ} {k : ℤ}

variable {T U V M : Arm w H} {W : α → Input → ℂ}

variable {n : ℕ} {X Y : Samples n} {ρ b : ℝ}
variable {P : Fin n → Label} {S : Finset (Fin n)} {x y : Marks w n}
variable {A : ℝ → ℕ+} {L : Period}

variable {o : α → Mesh 1} {u v : ℝ}


lemma Known.zero (k : ℤ) (A : ℝ → ℕ+) (X : Samples 0) : Known k A X := by
  intro P S
  refine ⟨1,tendsto_const_nhds.congr fun o => ?_⟩
  have e : S = ∅ := eq_empty_of_forall_notMem fun i => (Fin.elim0 i)
  rw [baseWord,basedWord,moment,e]
  simp only [prod_empty]
  exact (normalized (beta_pos _).le k (1:ℂ)).symm

lemma BelowTime.restrict {m : ℕ} (a : BelowTime k A n u v b) (l : m ≤ n) :
    BelowTime k A m u v b := fun j f => a j (f.trans l)

lemma unroll (c : SliceControl k) (a : BelowTime k A n (X.1 0) (X.1 1) b)
    (l : 1 ≤ n) (h : X ∈ separated n) (g : ∀ i, stamp X i < b) : Known k A X := by
  by_cases d : X.1 2 < b
  · exact a _ le_rfl X h rfl rfl d
  have e : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,l⟩,mem_univ _⟩
  obtain ⟨i,_,m⟩ := exists_max_image univ (stamp X) e
  obtain ⟨q,p,r⟩ := exists_between (g i)
  have f : ∀ j, stamp X j < q := fun j => (m j (mem_univ _)).trans_lt p
  have y := lt_of_le_of_lt (stamp_nn h.1 i) p
  have z := prolong (X:=retime X q) c a l (retime_separated h y f)
    r (r.le.trans (le_of_not_gt d))
  rw [retime_again h.1 y f,retime_same h.1] at z
  exact z

theorem BelowTime.grow (c : SliceControl k) (a : BelowTime k A n u v b) (p : 0 < b) :
    BelowTime k A n u v ((1+pitch n)*b) := by
  intro j l X h y z d
  rcases Nat.eq_zero_or_pos j with rfl|r
  · exact Known.zero k A X
  obtain ⟨s,f⟩ := vacant_interval l (fun i => X.2 i 2)
  let D : Axis → ℝ := Pi.single 2 s
  have g : ∀ i, stamp (translateData X D) i < b := by
    intro i
    have m : phaseOf (translateData X D) i < 1-pitch n := by
      simpa only [phaseOf,translateData,D,Pi.single_eq_same] using f i
    have w := mul_lt_mul_of_pos_right m (h.1 2)
    have b' : 0 ≤ 1-pitch n := (Int.fract_nonneg _).trans m.le
    have q := mul_le_mul_of_nonneg_left d.le b'
    change phaseOf (translateData X D) i * X.1 2 < b
    nlinarith only [q,w,mul_nonneg (sq_nonneg (pitch n)) p.le]
  rw [← y,← z] at a
  exact (unroll (X:=translateData X D) c (a.restrict l) r (translate_live h D) g).translate h.1

theorem BelowTime.all (c : SliceControl k) (a : BelowTime k A n u v b)
    (p : 0 < b) : ∀ d : ℝ, BelowTime k A n u v d := by
  have v₀ : 1 < 1+pitch n := lt_add_of_pos_right _ (pitch_pos _)
  have w (m : ℕ) : BelowTime k A n u v ((1+pitch n)^m*b) := by
    induction m with
    | zero => simpa using a
    | succ m ih =>
      rw [pow_succ',mul_assoc]
      exact ih.grow c (by have := pitch_pos n; positivity)
  intro d j l X h y z t
  obtain ⟨m,g⟩ := ((tendsto_pow_atTop_atTop_of_one_lt v₀).atTop_mul_const p |>.eventually
    (eventually_gt_atTop d)).exists
  exact w m j l X h y z (t.trans g)

def BoxData (k : ℤ) (A : ℝ → ℕ+) (n : ℕ) (u v b : ℝ) :=
  ∀ m : ℕ, m ≤ n → ∀ X : Samples m, X ∈ separated m →
    X.1 0 < u → X.1 1 < v → X.1 2 < b → Known k A X

theorem BoxData.step (c : SliceControl k) (a : BoxData k A n u v b)
    (p : 0 < b) (d : ℝ) : BoxData k A n d u v := by
  intro m l X h _ y z
  have r : BelowTime k A n (X.1 1) (X.1 2) b := by
    intro j f Y g x w t
    exact a j f Y g (x.trans_lt y) (w.trans_lt z) t
  apply Known.turn
  exact r.all c p (X.1 0 + 1) m l _ (rotate_separated h) rfl rfl (lt_add_one _)

theorem BoxData.all (c : SliceControl k) (a : BoxData k A n u v b)
    (x : 0 < u) (y : 0 < v) (p : 0 < b) (h : X ∈ separated n) : Known k A X := by
  have a₁ := a.step c p (X.1 2 + 1)
  have a₂ := a₁.step c y (X.1 1 + 1)
  have a₃ := a₂.step c x (X.1 0 + 1)
  exact a₃ n le_rfl X h (lt_add_one _) (lt_add_one _) (lt_add_one _)

#print axioms Known.zero
#print axioms BelowTime.restrict
#print axioms unroll
#print axioms BelowTime.grow
#print axioms BelowTime.all
#print axioms BoxData.step
#print axioms BoxData.all

end YMCS.Marked.XJ.Match.GapContinuation
