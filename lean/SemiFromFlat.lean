import SemiLocal

/-! # Semipositivity from unitary flatness near the common zero set -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation.Hodge
open ComplexGeometry.AnalyticGeometry.Exhaustion
open ANNS.ChapterIII.Ohsawa
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Semi
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace} {r n : ℕ}
    {U V : Opens X} {x : X}

/-- Positivity on the actual Chern matrix of a smooth Hermitian line metric. -/
def Nonnegative (b : AX.Pure n) (L : HolBundle.Object AX 1) (h : L.data.Metric) : Prop :=
  ∀ z, (centralCurvature h b z).PosSemidef

def FlatBy (b : AX.Pure n) (i : A.object ⟶ AX.object) (L : HolBundle.Object AX 1)
    (h : L.data.Metric) : Prop :=
  ∃ V : Opens X, (∀ p, i.val.base p ∈ V) ∧ ∀ z ∈ V, centralCurvature h b z = 0

variable [CompactSpace X] [T2Space X]

theorem from_flat {s : Fin r → Frame.sec M ⊤}
    (b : AX.Pure (n+r)) (hi : ClosedEmbedding.Presentation i)
    (tr : IsTransverse i b s) (hz : NoOtherZeros i s) (hM : Modules.Invertible M)
    (flat : FlatNear i M) (L : HolBundle.Object AX 1) (e : M ≅ L.sheaf) :
    ∃ h : L.data.Metric, Nonnegative b L h ∧ FlatBy b i L h := by
  obtain ⟨G,u,hc,hu⟩ := flat
  let D : Patches i M := ⟨G,u,hc,hu⟩
  obtain ⟨T,hop,ht,sub,a,pos,low⟩ := D.collar s hi hz
  obtain ⟨h⟩ := L.data.metric_exists
  obtain ⟨f,hf⟩ := global_sum s e h hM
  obtain ⟨hφ,hn⟩ := weight_metric e h b
    (D.local_weight s e h b hM hz hf hop ht sub pos low)
  let m := LineWeights.shift h hφ
  let Z : Set X := {z | centralCurvature m b z = 0}
  refine ⟨m,hn,⟨interior Z,isOpen_interior⟩,?_,fun _ hz => interior_subset hz⟩
  intro p
  apply mem_interior_iff_mem_nhds.mpr
  exact D.flat_weight s e h b hop ht hφ p (tr.at_frame p (D.u p) (D.center p)).1

end
end KT3.CI.Semi
#print axioms KT3.CI.Semi.from_flat
