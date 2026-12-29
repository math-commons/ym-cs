import SpectralContinue
import IntervalCubes

/-!
# Continue a single centered product and its two cyclic relabelings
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

variable {G : Ultrafilter α}
variable {F I : Finset (Fin n) → ℝ → ℂ}


lemma translate_local (k : ℤ) (P : Fin n → Label) (d : Axis → ℝ)
    (o : Observation 1 n) : localRead k P (translateObs d o) = localRead k P o := by
  let A := fun _ : ℝ => (2:ℕ+)
  have e (S : Finset (Fin n)) : baseWord k A P S (translateObs d o) = baseWord k A P S o :=
    (based_move _ _ _ S o.node (localList o.grid P) (fun j => snap (o.grid.sides j) (d j))).symm
  rw [from_base k A,from_base k A P o]
  simp only [e]

lemma LocalValue.translate {d : Axis → ℝ} (a : LocalValue k P (translateData X d))
    (h : X.1 ∈ sizes) : LocalValue k P X := by
  obtain ⟨z,p⟩ := a
  exact ⟨z,(p.comp (translate_limit h d)).congr (translate_local k P d)⟩

lemma LocalValue.turn (a : LocalValue k (backLabel ∘ P) (rotateData X)) :
    LocalValue k P X := by
  obtain ⟨z,p⟩ := a
  exact ⟨z,(p.comp (rotate_limit X)).congr (rotate_local k P)⟩

def LocalBox (k : ℤ) (P : Fin n → Label) (u v b : ℝ) :=
  ∀ X ∈ separated n, X.1 0 < u → X.1 1 < v → X.1 2 < b → LocalValue k P X

theorem LocalBox.spread (c : SliceControl k) (l : 1 ≤ n) (a : LocalBox k P u v b)
    (h : X ∈ separated n) (x : X.1 0 < u) (y : X.1 1 < v)
    (g : ∀ i, stamp X i < b) : LocalValue k P X := by
  by_cases d : X.1 2 < b
  · exact a X h x y d
  have e : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,l⟩,mem_univ _⟩
  obtain ⟨i,_,m⟩ := exists_max_image univ (stamp X) e
  obtain ⟨q,p,r⟩ := exists_between (g i)
  have f : ∀ j, stamp X j < q := fun j => (m j (mem_univ _)).trans_lt p
  have z := lt_of_le_of_lt (stamp_nn h.1 i) p
  have u₀ := retime_separated h z f
  have t := local_prolong (P:=P) c u₀ l (r.le.trans (le_of_not_gt d)) (by
    intro s hs b₀ y₀
    exact a _ (retime_separated u₀ hs b₀) x y (y₀.trans r))
  rw [retime_again h.1 z f,retime_same h.1] at t
  exact t

lemma LocalBox.grow (c : SliceControl k) (l : 1 ≤ n) (a : LocalBox k P u v b) (p : 0 < b) :
    LocalBox k P u v ((1+pitch n)*b) := by
  intro X h y z d
  obtain ⟨s,f⟩ := vacant_interval le_rfl (fun i => X.2 i 2)
  let D : Axis → ℝ := Pi.single 2 s
  apply LocalValue.translate (d:=D) _ h.1
  apply a.spread c l (translate_live h D) y z
  intro i
  have m : phaseOf (translateData X D) i < 1-pitch n := by
    simpa only [phaseOf,translateData,D,Pi.single_eq_same] using f i
  have w := mul_lt_mul_of_pos_right m (h.1 2)
  have b' : 0 ≤ 1-pitch n := (Int.fract_nonneg _).trans m.le
  have q := mul_le_mul_of_nonneg_left d.le b'
  change phaseOf (translateData X D) i * X.1 2 < b
  nlinarith only [q,w,mul_nonneg (sq_nonneg (pitch n)) p.le]

lemma LocalBox.turn (c : SliceControl k) (l : 1 ≤ n)
    (a : LocalBox k (backLabel ∘ P) u v b) (p : 0 < b) (d : ℝ) :
    LocalBox k P d u v := by
  have v₀ : 1 < 1+pitch n := lt_add_of_pos_right _ (pitch_pos _)
  have w (m : ℕ) : LocalBox k (backLabel ∘ P) u v ((1+pitch n)^m*b) := by
    induction m with
    | zero => simpa using a
    | succ m ih =>
      rw [pow_succ',mul_assoc]
      exact ih.grow c l (by have := pitch_pos n; positivity)
  obtain ⟨m,g⟩ := ((tendsto_pow_atTop_atTop_of_one_lt v₀).atTop_mul_const p |>.eventually
    (eventually_gt_atTop d)).exists
  intro X h t y z
  exact (w m (rotateData X) (rotate_separated h) y z (t.trans g)).turn

theorem single_box (c : SliceControl k) (l : 1 ≤ n)
    (a : LocalBox k (backLabel ∘ (backLabel ∘ (backLabel ∘ P))) u v b)
    (x : 0 < u) (y : 0 < v) (p : 0 < b) : Settles (localRead k P) := by
  intro X h
  have a₁ := a.turn c l p (X.1 2 + 1)
  have a₂ := a₁.turn c l y (X.1 1 + 1)
  have a₃ := a₂.turn c l x (X.1 0 + 1)
  exact a₃ X h (lt_add_one _) (lt_add_one _) (lt_add_one _)

#print axioms translate_local
#print axioms LocalValue.translate
#print axioms LocalValue.turn
#print axioms LocalBox.spread
#print axioms LocalBox.grow
#print axioms LocalBox.turn
#print axioms single_box

end YMCS.Marked.XJ.Match.GapContinuation
