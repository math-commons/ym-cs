import OctaveRank

/-!
# Two adjoining thermal counts from three partition functions at one cutoff
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
open Band
variable {l d : ℕ} {S : ℝ}
variable {B C D e b u v w : ℝ}
variable {Y A : ℕ → ℝ}

def secondCost (g : ℝ) (k : ℤ) (d : ℕ) (o : Mesh S) :=
  (2*log (rawMoment g k o 2) - log (rawMoment g k o 4) - log d)*d

lemma second_limit (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (h : 0 < t) (i : 0 < x) (j : 0 < y) (d : ℕ) :
    Tendsto (secondCost g k d) (atShape S t x y)
      (𝓝 (Band.cost (Stress.rect P) d (2*t) x y)) := by
  have q := raw_moment_limit (u:=(x/t,y/t)) (m:=2) p a h s (div_pos i h)
    (div_pos j h) (by decide)
  have r := raw_moment_limit (u:=(x/t,y/t)) (m:=4) p a h s (div_pos i h)
    (div_pos j h) (by decide)
  have v := ((((q.log (exp_pos _).ne').const_mul 2).sub
    (r.log (exp_pos _).ne')).sub_const (log d)).mul_const (d:ℝ)
  simp only [probMoment,logPower,log_exp,shapeFilter,box,Nat.cast_ofNat,div_mul_cancel₀ _ h.ne',
    one_mul] at v
  rw [show 4*t = 2*(2*t) by ring] at v
  unfold secondCost Band.cost Stress.rect
  convert v using 2
  ring

def WindowAt (g : ℝ) (k : ℤ) (d : ℕ) (S L e : ℝ) :=
  ∃ᶠ o in atShape S (L/4) L L, rawCost g k d o ≤ e ∧ -e ≤ secondCost g k d o

lemma WindowAt.limits (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (h : 0 < L) (v : WindowAt g k d S L e) :
    |Band.cost (Stress.rect P) d (L/4) L L| ≤ e ∧
    |Band.cost (Stress.rect P) d (L/2) L L| ≤ e := by
  have b : 0 < L/4 := by positivity
  have q := le_of_tendsto_of_frequently (limit_cost p a s b h h d) (v.mono fun _ m => m.1)
  have r := ge_of_tendsto_of_frequently (second_limit p a s b h h d) (v.mono fun _ m => m.2)
  rw [show 2*(L/4)=L/2 by ring] at r
  have t := count_anti (raw_trace p a) b h h (by linarith : L/4 ≤ L/2) d
  exact ⟨abs_le.mpr ⟨r.trans t,q⟩,abs_le.mpr ⟨r,t.trans q⟩⟩

lemma WindowAt.of_strict (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (h : 0 < L) (i : Band.cost (Stress.rect P) d (L/4) L L < e)
    (j : -e < Band.cost (Stress.rect P) d (L/2) L L) : WindowAt g k d S L e := by
  have b : 0 < L/4 := by positivity
  haveI : (atShape S (L/4) L L).NeBot := thermal_samples s _ (cell_live b h h)
  have q := second_limit p a s b h h d
  rw [show 2*(L/4)=L/2 by ring] at q
  exact (((limit_cost p a s b h h d).eventually (gt_mem_nhds i)).and
    (q.eventually (lt_mem_nhds j))).frequently.mono fun _ m => ⟨m.1.le,m.2.le⟩

#print axioms second_limit
#print axioms WindowAt.limits
#print axioms WindowAt.of_strict

end YMCS.Five.Exterior.Slab.SquareSequence
