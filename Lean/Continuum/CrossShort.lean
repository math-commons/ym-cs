import CrossRelative

/-!
# Testing at arbitrarily small time widths

An antipodal pair on any auxiliary rectangle has distinct times.
Consequently its vanishing can itself be proved by two singleton tests
on a shorter rectangle. The transverse counts remain unchanged.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut

variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period}
variable {n m d : ℕ} {X : Samples n} {S : Finset (Fin n)}
variable {x : Marks w n} {ρ σ : ℝ} {k : ℤ} {j : Axis} {p : Label}

variable {v R : α → ℝ} {B : Label → Prop}

def ShortTests (k : ℤ) (H : Filter α) (v R : α → ℝ) (B : Label → Prop) :=
  ∀ {p : Label}, B p → ∀ {L : Period} (h : L ∈ sizes),
    ∃ᶠ ρ in 𝓝[>] (0:ℝ), ∀ (r : 0 < ρ) {w : α → Mesh 1}, AtSpacing v w →
      Tendsto w H (approach thermalNode L) →
      Tendsto (fun u => (R u:ℂ)^2 *
        localRead k (fun _ => p) (pairAtPole (auxiliary h r (w u)))) H (𝓝 0)

lemma one_width (a : WordBudget k H v R B) (z : B p) (h : X ∈ separated n)
    (r : 0 < ρ) (g : AtSpacing v w) (t : x.Approaches H X) (i : Fin n)
    (b : Tendsto (fun u => (R u:ℂ)^2 *
      localRead k (fun _ => p) (pairAtPole (auxiliary h.1 r (w u)))) H (𝓝 0)) :
    Tendsto (amplitude k R h.1 r p {i} x) H (𝓝 0) := by
  have y : Tendsto (fun u => |R u| * diameterAmp k p (auxiliary h.1 r (w u))) H (𝓝 0) := by
    have e := b.norm.sqrt
    rw [norm_zero,Real.sqrt_zero] at e
    refine e.congr fun u => ?_
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,← diameter_norm,
      ← mul_pow,Real.sqrt_sq (by unfold diameterAmp normRP; positivity)]
  let d := middleTick x X ρ i
  have f : tiny H w d := middle_tiny r t i
  have l : tiny H w (-d) := by simpa only [neg_one_mul,Pi.neg_def] using f.times (-1)
  obtain ⟨C,c⟩ := amplitude_cap a z h r (singleton_slice X i) g (nudge_limit h.1 t l)
  have m := (y.mul_const C).sqrt
  rw [zero_mul,Real.sqrt_zero] at m
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold amplitude normRP; positivity) ?_ m
  filter_upwards [amplitude_midpoint k R h.1 r p t i f,c] with u s e
  apply Real.le_sqrt_of_sq_le
  refine s.trans ?_
  rw [diameter_eq]
  exact mul_le_mul_of_nonneg_left e (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

lemma short_thin (a : WordBudget k H v R B) (b : ShortTests k H v R B)
    (z : B p) : ThinNull k H v R 1 2 p := by
  intro n X c f h w x g t
  obtain ⟨ρ,d,r,u⟩ := ((b z h.1).and_eventually ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from
    self_mem_nhdsWithin).and (ready_small h.1))).exists
  have q := d r g (x.thermal t)
  have e (S : Finset (Fin n)) (s : Slice X S) (m : S.Nonempty) :
      Tendsto (amplitude k R h.1 r p S x) H (𝓝 0) := by
    obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm (f S s) (card_pos.mpr m))
    exact one_width a z h r g t i q
  rw [← single_word_eq]
  have y := controlled_read (B:=fun _ => True) (P:=fun _ => p) (W:=fun u _ => R u)
    (k:=k) h.1 r (u.split (by simp)) t (fun T l => null_gram a z h r l g t (e T l))
  exact y.2 ⟨⟨0,c⟩,mem_univ _,trivial⟩

lemma twice_thin (X : Samples n) (i : Fin n) (L : Period)
    (e : Fin m ≃ Bool × (↑({i} : Finset (Fin n)))) :
    Thin (doubled L (projection X {i}) e) 1 2 := by
  intro S f
  refine card_le_one.mpr fun u a v b => e.injective (Prod.ext ?_ ?_)
  · have z := f u a v b
    simp only [doubled,Function.comp_apply,positionsTwice,if_true] at z
    by_contra y
    obtain ⟨m,w⟩ := Int.fract_eq_fract.mp z
    exact opposite_face _ _ y m w
  exact Subtype.ext ((mem_singleton.mp (e u).2.property).trans (mem_singleton.mp (e v).2.property).symm)

theorem short_suffices (a : WordBudget k H v R B) (b : ShortTests k H v R B) :
    NullSingles k H v R B := by
  intro n X p z h ρ r w x g t i
  let S : Finset (Fin n) := {i}
  let E := (Fintype.equivFin (Bool × S)).symm
  let y : Marks (fun u => auxiliary h.1 r (w u)) (Fintype.card (Bool × S)) :=
    ⟨fun u => (joined x x h.1 r E u).node,fun u => (joined x x h.1 r E u).turns⟩
  have d := doubled_clear (shorter_pos h.1 r) (projected h (singleton_slice X i)) E
  have m := short_thin a b z (Fin.pos (E.symm (false,⟨i,mem_singleton_self _⟩)))
    (twice_thin X i _ E) d (x:=y) (fun j => g j) (joined_limit h.1 r E t t)
  have u := m.const_mul (∏ _j ∈ S, parity 2 p)
  rw [mul_zero] at u
  refine (amplitude_iff k R h.1 r p S t).mpr (u.congr fun j => ?_)
  exact (single_gram_join k R h.1 r p x E j).symm

theorem short_iff (a : WordBudget k H v R (fun _ => True))
    (y : ∀ p, B p → B (backLabel p)) :
    ShortTests k H v R B ↔ Invisible k H v R B := by
  have d : WordBudget k H v R B := fun _ h _ _ g t => a trivial h g t
  refine ⟨fun b => ?_,fun b => ?_⟩
  · intro n X h P w x g t i z
    exact sector_null a (short_suffices d b) y h P g t i z
  intro p z L h
  apply Eventually.frequently
  filter_upwards with ρ r w g t
  exact (pole_iff_invisible a y).mpr b z h r g t

end YMCS.Marked.XJ.Match.Cross.Gram.Board
