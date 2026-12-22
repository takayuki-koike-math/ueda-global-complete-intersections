import DPPositiveAdjunction
import ANNS.ChapterIII.SheafConnecting

/-! # Connectedness of smooth ample cuts -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

open AnalyticGeometry AnalyticGeometry.Cartier.Pullback
open KT3.IdealSequence RankDescent OrderedCech OrderedCech.Comparison

open HolBundle.Presentation.RealComparison AnalyticGeometry.Picard

variable {X Y : TopCat.{0}} {A : Atlas X} {B : Atlas Y} {i : B.object ⟶ A.object}

theorem scalar_lifts (hi : ClosedEmbedding.Presentation i)
    (hz : Subsingleton (Serre.Group A (sheaf i) 1)) :
    Function.Surjective ((restriction i).hom.app (op ⊤)) := by
  have h₁ : Subsingleton (Hs (forgetIdeal i) 1) := by
    let e := Underlying.compare (sheaf i) 1
    constructor
    intro s t
    exact e.symm.injective (hz.elim _ _)
  have h₂ : Subsingleton (Hs (ideal i) 1) := by
    have e (x : Hs (ideal i) 1) :
        Sheaf.H.map (kernelIso i).hom 1 (Sheaf.H.map (kernelIso i).inv 1 x) = x := by
      rw [← Sheaf.H.map_comp_apply,Iso.inv_hom_id]
      exact OrderedCech.Comparison.map_id x
    exact (Function.LeftInverse.injective e).subsingleton
  intro u
  exact (section_kernel (short hi) u).mp (h₂.elim _ _)

theorem scalar_restricted [CompactSpace X] [ConnectedSpace X]
    (hi : ClosedEmbedding.Presentation i) (hz : Subsingleton (Serre.Group A (sheaf i) 1))
    (f : Y → ℂ) (hf : ∀ y, B.Good f y) (x y : Y) : f x = f y := by
  let v := B.ofGood ⊤ f (fun z _ => hf z)
  obtain ⟨u,hu⟩ := scalar_lifts hi hz v
  obtain ⟨c,hc⟩ := KT3.IdealSequence.scalar (A := A) u
  have hv : B.object.scalar c = v := (i.property c).symm.trans
    ((congrArg (fun t => (restriction i).hom.app (op ⊤) t) hc).trans hu)
  have h (z : Y) : c = f z := congrArg (fun p : B.Ring ⊤ => p.val ⟨z,trivial⟩) hv
  exact (h x).symm.trans (h y)


theorem connected_of_ideal [CompactSpace X] [ConnectedSpace X] [Nonempty Y]
    (hi : ClosedEmbedding.Presentation i) (hz : Subsingleton (Serre.Group A (sheaf i) 1)) :
    ConnectedSpace Y := by
  suffices PreconnectedSpace Y from { toPreconnectedSpace := this, toNonempty := inferInstance }
  constructor
  intro U V hu hv huv x y
  obtain ⟨p,_,hp⟩ := x
  obtain ⟨q,_,hq⟩ := y
  by_contra hh
  let f : Y → ℂ := fun z => if z ∈ U then 1 else 0
  have hv' (z : Y) (hz : z ∈ V) : z ∉ U := fun h => hh ⟨z,trivial,h,hz⟩
  have hf (z : Y) : B.Good f z := by
    rcases huv (Set.mem_univ z) with h | h
    · apply (Atlas.good_const 1).congr
      filter_upwards [hu.eventually_mem h] with a ha
      exact (ite_eq_left ha).symm
    · apply (Atlas.good_const 0).congr
      filter_upwards [hv.eventually_mem h] with a ha
      exact (ite_eq_right (hv' _ ha)).symm
  have e := scalar_restricted hi hz f hf p q
  simp [f,hp,hv' q hq] at e

end
end KT3.CI.DP
#print axioms KT3.CI.DP.scalar_lifts
#print axioms KT3.CI.DP.scalar_restricted
#print axioms KT3.CI.DP.connected_of_ideal
