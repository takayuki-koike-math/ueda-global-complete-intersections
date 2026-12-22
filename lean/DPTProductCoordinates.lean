import DPTProductFrame
import DPBertiniSections

/-! # §2.1. Evaluation in powers of one frame at each point -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle KodairaEmbedding AnalyticGeometry
open scoped Topology Classical TensorProduct
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open CurveIndex
variable {T : Stage}

open Down.Bertini
namespace Graded

def pick (T : Stage) (x : T.X) : (base T).I :=
  (Section.covers (R := T.A.object) (base T) x).choose

def point (T : Stage) (x : T.X) : (base T).family (pick T x) :=
  ⟨x,(Section.covers (R := T.A.object) (base T) x).choose_spec⟩

def read (L : HolBundle.Object T.A 1)
    (d : ∀ i : (base T).I, Frame L.sheaf ((base T).family i))
    (s : sec L.sheaf ⊤) (x : T.X) : ℂ :=
  coordValue (T := ⟨T.X,T.A,L⟩) (d (pick T x)) (point T x) s

theorem read_injective (L : HolBundle.Object T.A 1)
    (d : ∀ i : (base T).I, Frame L.sheaf ((base T).family i)) :
    Function.Injective (read (T := T) L d) := by
  intro s t e
  apply L.data.predicate.ext
  intro y
  let z := point T y.val
  let a := d (pick T y.val)
  have h (u : sec L.sheaf ⊤) :
      sectionAt L u y.val = read (T := T) L d u y.val • L.data.predicate.ev (vec a le_rfl 1) z := by
    have hu := sectionAt_coord (T := ⟨T.X,T.A,L⟩) u a le_rfl z
    rw [components_val _ _ le_rfl z] at hu
    exact hu
  change sectionAt L s y.val = sectionAt L t y.val
  rw [h,h,e]

def secOf (T : Stage) (k : ℕ) : Rk T k ≃+ T.Global k :=
  ((Line.power T.L k).data.fromSheaf ⊤).symm

theorem secOf_smul (T : Stage) (k : ℕ) (c : ℂ) (u : Rk T k) :
    secOf T k (c • u) = T.A.object.scalar c • secOf T k u := by
  obtain ⟨s,rfl⟩ := ((Line.power T.L k).data.fromSheaf ⊤).surjective u
  apply (secOf T k).symm.injective
  rw [AddEquiv.symm_apply_apply]
  unfold secOf
  rw [AddEquiv.symm_apply_apply]
  rfl

end Graded
open KT3.CI.DP.Hilbert.Graded

def coordSec (s : sec T.L.sheaf ⊤) : T.X → ℂ :=
  Graded.read (T := T) T.L (base T).frame s

theorem coordSec_proportional (s t : sec T.L.sheaf ⊤) (c : ℂ)
    (e : coordSec s = c • coordSec t) : s = T.A.object.scalar c • t := by
  apply read_injective (T := T) T.L (base T).frame
  funext x
  exact (congrFun e x).trans
    (coordValue_scalar (T := T) ((base T).frame (pick T x)) (point T x) c t).symm

def encode (T : Stage) (k : ℕ) : Rk T k →ₗ[ℂ] (T.X → ℂ) where
  toFun u := Graded.read (T := T) (Line.power T.L k) (Graded.frame (base T) k) (secOf T k u)
  map_add' u v := by
    funext x
    rw [map_add]
    exact map_add (coordValue (T := ⟨T.X,T.A,Line.power T.L k⟩)
      (Graded.frame (base T) k (pick T x)) (point T x)) _ _
  map_smul' c u := by
    funext x
    rw [secOf_smul]
    exact coordValue_scalar (T := ⟨T.X,T.A,Line.power T.L k⟩)
      (Graded.frame (base T) k (pick T x)) (point T x) c _

theorem encode_injective (T : Stage) (k : ℕ) : Function.Injective (encode T k) :=
  (read_injective (T := T) (Line.power T.L k) (Graded.frame (base T) k)).comp
    (secOf T k).injective

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Graded.pick
#print axioms KT3.CI.DP.Hilbert.Graded.point
#print axioms KT3.CI.DP.Hilbert.Graded.read
#print axioms KT3.CI.DP.Hilbert.Graded.read_injective
#print axioms KT3.CI.DP.Hilbert.Graded.secOf
#print axioms KT3.CI.DP.Hilbert.Graded.secOf_smul
#print axioms KT3.CI.DP.Hilbert.coordSec
#print axioms KT3.CI.DP.Hilbert.coordSec_proportional
#print axioms KT3.CI.DP.Hilbert.encode
#print axioms KT3.CI.DP.Hilbert.encode_injective
