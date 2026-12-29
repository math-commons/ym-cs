import ThinCooling

/-!
# An inverse-purity threshold depending only on the rank ceiling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Thin
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

def reading (F : Box) (t : ℝ) := countAt (fun v => F v 2 2) t

def Enough (r : ℕ) (B : ℝ) :=
  0 ≤ B ∧ ∀ {g : ℝ} {m : ℤ} {Q : Period → ℝ} {L t : ℝ},
    Candidate g m Q → 0 < g → 0 < L → 0 < t → t ≤ 1/2 →
    reading (box Q L) t ≤ ((r:ℝ)+1)*(1-(B*t)^2) → Stable (Stress.rect Q) r

theorem enough (o : 0 < r) : ∀ᶠ B in atTop, Enough r B := by
  obtain ⟨ε,e,h⟩ := positive o
  have u := (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).atTop_div_const (by norm_num : (0:ℝ) < 2)
  have v := (tendsto_exp_neg_atTop_nhds_zero.comp u).const_mul ((r:ℝ)+1)
  rw [mul_zero] at v
  filter_upwards [eventually_ge_atTop 0,v.eventually
    (gt_mem_nhds (show 0 < r.factorial * ε by positivity))] with B p j
  refine ⟨p,?_⟩
  intro g m Q L t a q i d b z
  obtain ⟨X,w⟩ := (unpriced q a i).lists two_pos two_pos
  refine h.population a q i ⟨X,w,(cover w d b p z).trans ?_⟩
  rw [neg_div]
  exact le_of_lt j

theorem floor (h : Enough r B) (a : Candidate g₂ k P) (q : 0 < g₂)
    (w : ¬ Stable (Stress.rect P) r) (i : 0 < R) (j : 0 < t) (b : t ≤ 1/2) :
    ((r:ℝ)+1)*(1-(B*t)^2) < reading (box P R) t :=
  lt_of_not_ge fun e => w (h.2 a q i j b e)

theorem reaches (h : Enough r B) (a : Candidate g₂ k P) (q : 0 < g₂)
    (j : 0 < t) (b : t ≤ 1/2) (v : C ≤ ((r:ℝ)+1)*(1-(B*t)^2))
    (p : ∃ R, 0 < R ∧ reading (box P R) t ≤ C) : Stable (Stress.rect P) r := by
  obtain ⟨_,i,c⟩ := p
  exact h.2 a q i j b (c.trans v)

#print axioms enough
#print axioms floor
#print axioms reaches

end YMCS.Five.Exterior.OneSquare.Thin
