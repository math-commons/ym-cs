import IntervalAnchor

/-!
# Change one period while holding physical insertion times fixed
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


def stamp (X : Samples n) (i : Fin n) := phaseOf X i * X.1 2

def retime (X : Samples n) (q : ℝ) : Samples n :=
  (fun j => if j = 2 then q else X.1 j,
    fun i j => if j = 2 then stamp X i / q + (⌊X.2 i 2⌋:ℝ) else X.2 i j)

lemma stamp_nn (h : X.1 ∈ sizes) (i : Fin n) : 0 ≤ stamp X i :=
  mul_nonneg (Int.fract_nonneg _) (h 2).le

lemma stamp_lt (h : X.1 ∈ sizes) (i : Fin n) : stamp X i < X.1 2 :=
  mul_lt_of_lt_one_left (h 2) (Int.fract_lt_one _)

lemma time_phase (h : X.1 ∈ sizes) (p : 0 < t) {i : Fin n} (g : stamp X i < t) :
    phaseOf (retime X t) i = stamp X i / t := by
  simp only [phaseOf,retime,if_true,Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨div_nonneg (stamp_nn h i) p.le,(div_lt_one p).mpr g⟩

lemma retime_same (h : X.1 ∈ sizes) : retime X (X.1 2) = X := by
  refine Prod.ext (funext fun j => ?_) (funext fun i => funext fun j => ?_)
  · by_cases d : j = 2 <;> simp [retime,d]
  by_cases d : j = 2
  · subst j
    simp only [retime,if_true,stamp,mul_div_cancel_right₀ _ (h 2).ne',phaseOf,Int.fract_add_floor]
  simp [retime,d]

lemma retime_again (h : X.1 ∈ sizes) (p : 0 < t)
    (g : ∀ i, stamp X i < t) (q : ℝ) : retime (retime X t) q = retime X q := by
  refine Prod.ext (funext fun j => ?_) (funext fun i => funext fun j => ?_)
  · by_cases d : j = 2 <;> simp [retime,d]
  by_cases d : j = 2
  · subst j
    have a : stamp (retime X t) i = stamp X i := by
      rw [stamp,time_phase h p (g i)]
      exact div_mul_cancel₀ _ p.ne'
    have l : ⌊(retime X t).2 i 2⌋ = ⌊X.2 i 2⌋ := by
      simp only [retime,if_true,Int.floor_add_intCast,Int.floor_eq_zero_iff.mpr
        ⟨div_nonneg (stamp_nn h i) p.le,(div_lt_one p).mpr (g i)⟩,zero_add]
    exact congrArg₂ (· + ·) (congrArg (· / q) a) (congrArg Int.cast l)
  simp [retime,d]

lemma retime_pos (h : X.1 ∈ sizes) (p : 0 < t) : (retime X t).1 ∈ sizes := by
  intro j
  by_cases d : j = 2
  · simpa [retime,d] using p
  simpa [retime,d] using h j

lemma retime_separated (h : X ∈ separated n) (p : 0 < t) (g : ∀ i, stamp X i < t) :
    retime X t ∈ separated n := by
  refine ⟨retime_pos h.1 p,fun i j e => ?_⟩
  obtain ⟨d,v⟩ := h.2 i j e
  refine ⟨d,?_⟩
  by_cases a : d = 2
  · subst d
    intro m f
    have q : phaseOf (retime X t) i = phaseOf (retime X t) j :=
      Int.fract_eq_fract.mpr ⟨m,f⟩
    rw [time_phase h.1 p (g i),time_phase h.1 p (g j)] at q
    have b : phaseOf X i = phaseOf X j :=
      mul_right_cancel₀ (h.1 2).ne' (div_left_inj' p.ne' |>.mp q)
    obtain ⟨z,y⟩ := Int.fract_eq_fract.mp b
    exact v z y
  simpa only [retime,if_neg a] using v

#print axioms stamp_nn
#print axioms stamp_lt
#print axioms time_phase
#print axioms retime_same
#print axioms retime_again
#print axioms retime_pos
#print axioms retime_separated

end YMCS.Marked.XJ.Match.GapContinuation
