import PeriodApprox
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {z : ι → ℕ → ℝ}

open Bridge.Chart
open Vacuum.Forest (count)
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Slice.Continuation.Combined.Axial ( input_count input_size)
variable {l : ℕ+} {B V : ℝ} {β c : ι → ℝ} {K : ℤ}
  {M : Shape} {D : ι → ℕ} {h : ℕ} {w : ι → Shape → ℝ}

open Vacuum.Slice.Continuation.Combined.Axial (input_full input_half input_ratio doubled halved)
variable {U : ι → Shape} {P : Axis → ℝ}

/-- A statement only on compatible lengths. -/
def Testing (l : ℕ+) (D : ι → ℕ) (w : ι → Shape → ℝ) (G : Filter ι) :=
  ∀ h M, Settles G (traceAt l D w h M)

def moving (w : ι → Shape → ℝ) (U : ι → Shape) := fun i => w i (U i)

def scaled (l : ℕ+) (D : ι → ℕ) (w : ι → Shape → ℝ) (U : ι → Shape) :=
  fun i => unitValue (l.val^(D i)) (w i) (U i)

lemma Testing.shift (s : Testing l D w G) (h : ℕ) :
    Testing l (fun i => D i-h) w G := by
  intro j M
  refine (s (h+j) M).change ?_
  exact Eventually.of_forall fun i => by simp only [traceAt,Nat.sub_sub]

lemma Testing.charge (s : Testing l D w G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in G, spread l (D i) (w i) ≤ A := by
  obtain ⟨y,q⟩ := s 0 (halved 1)
  obtain ⟨z,v⟩ := s 0 (doubled 1)
  have u := ((q.const_mul 2).sub v).eventually (gt_mem_nhds (lt_add_one _))
  exact ⟨max 0 (2*y-z+1),le_max_left _ _,u.mono fun i h => h.le.trans (le_max_right _ _)⟩

lemma Testing.fixed (s : Testing l D w G) (b : Tendsto D G atTop)
    (j : ℕ) (M : Shape) :
    Settles G (scaled l D w (fun i => inputGrid l (D i-j) M)) := by
  obtain ⟨x,p⟩ := s j M
  have y := (p.div_const (count M)).const_mul (((l.val:ℝ)^j)^3)
  refine ⟨_,y.congr' ?_⟩
  filter_upwards [b.eventually (eventually_ge_atTop j)] with i t
  dsimp only [traceAt,scaled,unitValue]
  rw [input_count,Nat.cast_pow]
  have d : (l.val:ℝ)^D i = (l.val:ℝ)^j*(l.val:ℝ)^(D i-j) := by rw [← pow_add,Nat.add_sub_of_le t]
  have a := Vacuum.Forest.count_pos M
  rw [d]
  field_simp

end
end YMCS.Torus.ShortTrace
