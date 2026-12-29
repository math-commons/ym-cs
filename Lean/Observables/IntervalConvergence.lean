import IntervalOrdinary

/-!
# Convergence on short empty intervals implies convergence at every positive length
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


lemma Control.capped (h : Control k T U V M W) (S : Arm w H) :
    Capped H (fun i => slabReading k T U V M.len W i (S.len i)) := by
  obtain ⟨D,a⟩ := h.estimate
  have l := ((ratio_limit k T U V S h.small).pow 2).const_mul D
  refine ⟨Real.sqrt (D * (ratio k T.size U.size V.size S.size)^2 + 1),?_⟩
  filter_upwards [a,l.eventually (gt_mem_nhds (lt_add_one _))] with i g b
  obtain ⟨c,q,r⟩ := g
  have s : 0 < S.len i := by have := S.big i; omega
  have z := integral_poly r (beta_pos _).le (by have := T.big i; omega)
    s {0} (fun _ : ℕ => 1) (fun _ => S.len i) (fun _ _ => s) (δ:=1)
    (by intro x hx; simp [abs_of_nonneg (pow_nonneg hx.1 (S.len i))])
  simp only [sum_singleton,Complex.ofReal_one,one_mul] at z
  exact Real.le_sqrt_of_sq_le (z.trans ((mul_le_mul_of_nonneg_right q (sq_nonneg _)).trans b.le))

lemma Control.coherence (h : Control k T U V M W) (J K : Arm w H) (e : J.size = K.size) :
    Tendsto (fun i => slabReading k T U V M.len W i (J.len i) -
      slabReading k T U V M.len W i (K.len i)) H (𝓝 0) := by
  obtain ⟨D,a⟩ := h.estimate
  obtain ⟨_,_,y,z⟩ := equal_weights T J U V K k h.small e
  have l := ((y.sub z).pow 2).const_mul D
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at l
  refine limit_of_squares ?_ l
  filter_upwards [a] with i g
  obtain ⟨c,q,r⟩ := g
  exact (r.variation (beta_pos _).le (by have := T.big i;omega)
    (s:=J.len i) (l:=K.len i) (by have := J.big i;omega) (by have := K.big i;omega)).trans
      (mul_le_mul_of_nonneg_right q (sq_nonneg _))

lemma Control.unweight (h : Control k T U V M W) (S : Arm w H) {z : ℂ}
    (p : Tendsto (fun i => slabReading k T U V M.len W i (S.len i)) H (𝓝 z)) :
    Tendsto (fun i => plain k U V M W i (S.len i)) H
      (𝓝 (z/(ratio k T.size U.size V.size (M.size+S.size) : ℂ))) := by
  have q := (ratio_limit k T U V (joinedArm M S) h.small).ofReal
  refine (p.div q (Complex.ofReal_ne_zero.mpr (ratio_pos _ _ _ _ _).ne')).congr fun i => ?_
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

lemma Control.cluster {A : Ultrafilter α} {t u v m : Arm w (A:Filter α)}
    (h : Control k t u v m W) : ∃ f, OrdinaryLimit k t u v m W f := by
  have l (s : ℝ) (hs : 0 < s) : ∃ z, Tendsto
      (fun i => slabReading k t u v m.len W i ((gapArm h.small hs).len i))
        (A:Filter α) (𝓝 z) := by
    obtain ⟨_,b⟩ := h.capped (gapArm h.small hs)
    obtain ⟨z,_,q⟩ := YMCS.Marked.Strip.ultralimit (W:=A) b
    exact ⟨z,q⟩
  choose z q using l
  refine ⟨fun s => if a : 0 < s then z s a/(ratio k t.size u.size v.size (m.size+s) : ℂ)
    else 0,h,?_⟩
  intro S
  rw [dif_pos S.pos]
  apply h.unweight
  have a := (h.coherence S (gapArm h.small S.pos) rfl).add (q S.size S.pos)
  simpa only [zero_add,sub_add_cancel] using a

def restrictArm {G : Filter α} (a : G ≤ H) (T : Arm w H) : Arm w G :=
  ⟨T.len,T.big,T.size,T.pos,T.reaches.mono_left a⟩

lemma Control.restrict {G : Filter α} (h : Control k T U V M W) (a : G ≤ H) :
    Control k (restrictArm a T) (restrictArm a U) (restrictArm a V) (restrictArm a M) W := by
  obtain ⟨D,l⟩ := h.estimate
  exact ⟨h.small.mono_left a,D,l.filter_mono a⟩

/-- One canonical rounding at each short length suffices. The conclusion allows
all moving integer choices of the empty interval with a fixed positive limit. -/
theorem Control.continue_from_short [H.NeBot] (h : Control k T U V M W) (p : 0 < t)
    (a : ∀ s, ∀ hs : 0 < s, s < t → ∃ z, Tendsto
      (fun i => plain k U V M W i ((gapArm h.small hs).len i)) H (𝓝 z)) :
    ∃ f, OrdinaryLimit k T U V M W f := by
  have l := Ultrafilter.of_le H
  obtain ⟨f,b⟩ := (h.restrict l).cluster
  refine ⟨f,h,?_⟩
  intro S
  rw [tendsto_iff_ultrafilter]
  intro B v
  obtain ⟨g,c⟩ := (h.restrict v).cluster
  have q : ∀ s, 0 < s → s < t → f s = g s := by
    intro s hs ht
    obtain ⟨z,r⟩ := a s hs ht
    let K := gapArm h.small hs
    exact (tendsto_nhds_unique (b.reaches (restrictArm l K)) (r.mono_left l)).trans
      (tendsto_nhds_unique (r.mono_left v) (c.reaches (restrictArm v K)))
  rw [ordinary_unique b c rfl rfl rfl rfl p q S.size S.pos]
  exact c.reaches (restrictArm v S)

#print axioms Control.capped
#print axioms Control.coherence
#print axioms Control.unweight
#print axioms Control.cluster
#print axioms Control.restrict
#print axioms Control.continue_from_short

end YMCS.Marked.XJ.Match.GapContinuation
