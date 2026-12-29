import QuantizeGate

/-!
# Passing from a finite gate to the actual signed lattice integral
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Quantize
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}


open scoped Matrix.Norms.Frobenius
variable {x y z : ℝ}

open CrossTrace (Grid Tests Probe approx raw prob Tracks duo earlyPart latePart)


variable {o : Fin m} {P Q : Grid m} {D : Table m}
variable {α : Type} {L : Filter α} {P' Q' : α → Grid m} {D' : α → Table m}

open CrossTrace (Rep represent blank)
variable {X Y : Tests a b r m}
variable {W : AllMat (Row (dim 1 a b)) → Mat J} {d₀ : Amplifies (fun z => z^l) W}

set_option maxHeartbeats 1000000 in
theorem signed (p : 0 ≤ β) (l : ℕ)
    (e : v = r+1+s) (k : t = n+1+r) (q : u = t+1+v) (w : v = t+1+t)
    (x : ∀ i, Continuous (X i)) (y : ∀ i, Continuous (Y i))
    (g : X o = fun _ => 1) (z : Y o = fun _ => 1) :
    Fits o (fun i j => raw β l (earlyPart e (X i)) (earlyPart e (X j)))
      (fun i j => raw β l (latePart k (Y i)) (latePart k (Y j)))
      (fun i j => raw β l (duo e k q (Y i.2) (X i.1)) (duo e k q (Y j.2) (X j.1))) := by
  refine Fits.limit (L:=atTop (α:=ℕ))
    (P':=fun j i k' => approx β j l (earlyPart e (X i)) (earlyPart e (X k')))
    (Q':=fun j i k' => approx β j l (latePart k (Y i)) (latePart k (Y k')))
    (D':=fun j i k' => approx β j l (duo e k q (Y i.2) (X i.1)) (duo e k q (Y k'.2) (X k'.1)))
    (fun i j => CrossTrace.approx_limit p l (CrossTrace.early_cont (x i)) (CrossTrace.early_cont (x j)))
    (fun i j => CrossTrace.approx_limit p l (CrossTrace.late_cont (y i)) (CrossTrace.late_cont (y j)))
    (fun i j => CrossTrace.approx_limit p l (CrossTrace.duo_cont (y i.2) (x i.1))
      (CrossTrace.duo_cont (y j.2) (x j.1))) (.of_forall fun j => ?_)
  let D := dim 1 a b
  obtain ⟨J,f₀,d,k₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) p j h)
  exact gate (p:=p) (j:=j) (W:=F) (d₀:=h) T e k q w x y g z

lemma rate_raw {ι : Type} (p : 0 ≤ β) (l : ℕ) (f : ι → Probe a b r) (c : ℝ) :
    rate c (fun i j => raw β l (f i) (f j)) =
      rate (c * mass β l a b r r) (fun i j => prob β l (f i) (f j)) := by
  funext i j
  rw [rate,CrossTrace.raw_prob p,rate,Complex.ofReal_mul,mul_assoc]

#print axioms signed
#print axioms rate_raw

end YMCS.Marked.Quantize
