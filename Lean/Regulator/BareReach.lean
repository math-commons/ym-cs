import HighGrid

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable (l : ℕ+) (M : Shape) (U : Field (fine l M)) (V : Field M)

def face_term (x : Site (fine l M)) (i : Axis) (X : Space2 l M) :=
  1 - (Torus.face (displace l M U X.ofLp) x (i+1) (i+2)).val.trace.re / 2

lemma face_local (x : Site (fine l M)) (i : Axis) :
    Local (anchor l M) (scaledSite l x) 1 (face_term l M U x i) := by
  intro X Y h
  have a (j : Axis) : dist (scaledSite l (Torus.step x j)) (scaledSite (M := M) l x) ≤ 1 := by
    rw [dist_comm]
    exact (unit_step x j).trans ((div_le_one (by positivity : (0:ℝ)<l.val)).mpr (by exact_mod_cast l.property))
  unfold face_term Torus.face
  rw [displace_eq h x _ (by simp),displace_eq h _ _ (a _),displace_eq h _ _ (a _),
    displace_eq h x _ (by simp)]

lemma lag_local (i : Axis) (x : Site M) :
    Local (anchor l M) (scaledSite l (start l x)) 13
      (fun X => defect (lag l M (displace l M U X.ofLp) V (x,i))) := by
  intro X Y h
  have t : predict l M (displace l M U X.ofLp) (x,i) =
      predict l M (displace l M U Y.ofLp) (x,i) :=
    MeanSeries.predict_local (scaledSite l) unit_step x (displace_eq h) i
  simp only [lag,t]

theorem local_energy :
    NoCross (anchor l M) 26 (fun X => energy (displace l M U X.ofLp)) := by
  exact HighForm.Series.total (f := fun x X => ∑ i, face_term l M U x i X)
    (fun x => HighForm.Series.total fun i =>
      HighForm.Series.split (face_local l M U x i) (by norm_num))

theorem local_distance :
    NoCross (anchor l M) 26 (fun X => distance l M (displace l M U X.ofLp) V) := by
  exact HighForm.Series.total (f := fun i X => ∑ x, defect (lag l M (displace l M U X.ofLp) V (x,i)))
    (fun i => HighForm.Series.total fun x =>
      HighForm.Series.split (lag_local l M U V i x) (by norm_num))

variable {l M U V}

/-- Exact absence of mixed variations for well separated triples,
including all normalizations and the fallback of the compact mean. -/
theorem first_range {τ : ℝ} (W : Form (bare l M τ energy V U)) :
    Reach (anchor l M) W.op 26 :=
  HighForm.Series.reach W.symm W.second (HighForm.Series.combine
    (local_energy l M U) (local_distance l M U V) l.val τ)

theorem initial_range {τ β : ℝ} (hb : 0 < β)
    (W : Form (bare l M τ (normalizedAction β (fun Z => β*energy Z)) V U)) :
    Reach (anchor l M) W.op 26 := by
  have e : normalizedAction β (fun Z : Field (fine l M) => β*energy Z) = energy := by
    funext Z
    rw [normalizedAction,mul_div_cancel_left₀ _ hb.ne']
  apply HighForm.Series.reach W.symm W.second
  rw [e]
  exact HighForm.Series.combine (local_energy l M U) (local_distance l M U V) l.val τ


end
end YMCS.Torus.Vacuum.Slice
