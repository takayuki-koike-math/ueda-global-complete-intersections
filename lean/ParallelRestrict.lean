import ParallelPatch

/-! # Restriction of a parallel patch without changing its coefficient functions -/

namespace KT3
open Filter Topology Set Step2Flat
open scoped ContDiff ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6200

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {α β : E → Form E 1} {p : ℕ}

def TubeFrame.restrict (T : TubeFrame U α β) {W : Set E} (hs : W ⊆ U) : TubeFrame W α β :=
  { T with
    maps := fun _ hx => T.maps (hs hx)
    smoothπ := T.smoothπ.mono hs
    smoothv := T.smoothv.mono hs
    pull := fun y hy => T.pull y (hs hy)
    twist := fun y hy => T.twist y (hs hy) }

namespace ParallelPatch
variable [FiniteDimensional ℝ E] (P : ParallelPatch α p) {W : Set E}
    (ho : IsOpen W) (hc : IsPreconnected W) (hs : W ⊆ P.U) (hne : W.Nonempty)

def restrict (ho : IsOpen W) (hc : IsPreconnected W) (hs : W ⊆ P.U) (hne : W.Nonempty) : ParallelPatch α p where
  J := P.J
  s := P.s
  k := P.k
  U := W
  V := P.V ∩ W
  ho := ho
  conn := hc
  hv := P.hv.inter ho
  sub := inter_subset_right
  dense := by
    intro x hx
    rw [mem_closure_iff]
    intro D hd hD
    obtain ⟨y,⟨hy,hw⟩,hv⟩ := mem_closure_iff.mp (P.dense (hs hx)) (D ∩ W)
      (hd.inter ho) ⟨hD,hx⟩
    exact ⟨y,hy,hv,hw⟩
  χ := P.χ
  weight := fun j hj => (P.weight j hj).mono hs
  partition := fun y hy => P.partition y hy.1
  β := P.β
  Ξ := P.Ξ
  smoothΞ := P.smoothΞ.mono inter_subset_left
  closedΞ := fun y hy => P.closedΞ y hy.1
  n := P.n
  z := P.z
  smoothz := P.smoothz.mono hs
  maximal := fun y hy => P.maximal y hy.1
  q := P.q
  hol := fun j hj y hy => P.hol j hj y hy.1
  frame := fun j => (P.frame j).restrict hs
  τ := P.τ
  atPoint := by
    intro j hj
    obtain ⟨x,hx,he⟩ := P.atPoint j hj
    obtain ⟨y,hy⟩ := hne
    exact ⟨y,hy,(P.frame j).transition (P.frame P.k) P.ho P.conn hx he y (hs hy)⟩
  w := P.w
  r := P.r
  smoothr := fun j hj => (P.smoothr j hj).mono hs
  quotient := fun j hj y hy => P.quotient j hj y hy.1
  pole := fun j => ⟨(P.pole j).N,(P.pole j).smooth.mono hs,fun y hy => (P.pole j).simple y hy.1⟩

theorem restrict_total :
    (P.restrict ho hc hs hne).toRegularized.toPartition.total =
      P.toRegularized.toPartition.total := rfl

theorem restrict_B : (P.restrict ho hc hs hne).toRegularized.B = P.toRegularized.B := rfl

end ParallelPatch
end
end KT3
#print axioms KT3.ParallelPatch.restrict
#print axioms KT3.ParallelPatch.restrict_total
#print axioms KT3.ParallelPatch.restrict_B
