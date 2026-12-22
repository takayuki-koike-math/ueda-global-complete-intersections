import DPLowerJacobianRank

/-! # §2.2. Transverse disks before establishing connectedness -/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry
variable {T : Stage} {r : ℕ}


variable {s : Fin (r+1) → sec T.L.sheaf ⊤} {b : T.A.Pure (r+2)} (h : FullRank s b)

include h in
theorem FullRank.ambient_disk (j : Fin (r+1)) (x : T.X) (hx : x ∈ partialZero s j.val) :
    ∃ (W : Opens T.X) (a : Frame T.L.sheaf W) (f : H 1 → T.X),
      x ∈ W ∧ f 0 = x ∧ (Atlas.plain 1).RegularAt T.A f 0 ∧
      ∀ᶠ t in 𝓝 0, f t ∈ partialZero s (j.val+1) ∧ components s a (f t) j = t 0 := by
  obtain ⟨W,a,hw,ha⟩ := h j x hx
  have bd : T.A.Pure ((j.val+1)+(r-j.val+1)) := by
    rw [show j.val+1+(r-j.val+1) = r+2 by omega]
    exact b
  let ri : (Atlas.plain 1).Regular T.A (fun _ => x) := fun z =>
    (Atlas.regularAt_iff (A := Atlas.plain 1) (F := fun _ => x) (x := z)
      (T.A.admits_chart x) (T.A.mem x)).mpr ⟨continuousAt_const,fun _ => Atlas.good_const _⟩
  let i := Atlas.morphism ri
  have tr : IsTransverse (Y := TopCat.of (H 1)) (A := Atlas.plain 1) i bd (suffix s j) :=
    fun _ => ⟨W,a,hw,(suffix_zero s j a hw).mp hx,
      rank_dimension (x := x) (f := components (suffix s j) a) b bd (by omega) ha⟩
  let : ConnectedSpace (TopCat.of (H 1)) := inferInstanceAs (ConnectedSpace (H 1))
  obtain ⟨f,ef,hf,hj⟩ := tr.disk (p := 0) 0 a hw
  refine ⟨W,a,f,hw,ef,hf,?_⟩
  filter_upwards [hj] with t ht
  refine ⟨tail_zero j a ht.2.1 ht.2.2,?_⟩
  change components (suffix s j) a (f t) 0 = t 0
  rw [ht.2.2,Pi.smul_apply,smul_eq_mul,ray_zero,mul_one]


include h in
theorem FullRank.member_rank (j : Fin (r+1))
    (B : Member T (partialZero s (j.val+1)) (j.val+2)) (hl : B.Lifts) :
    B.Transverse s j := by
  intro x hx
  have hx' : B.incl.val.base x ∈ partialZero s j.val :=
    (partial_next s j _).mpr ⟨B.contains x,hx⟩
  obtain ⟨W,a,f,hw,ef,hf,hj⟩ := h.ambient_disk j _ hx'
  obtain ⟨g,eg,hg,eh⟩ := hl x f ef hf (hj.mono fun _ ht => ht.1)
  let w : B.V.X → H 1 := fun y _ => components s a (B.incl.val.base y) j
  have hgood : B.V.A.Good w x := by
    apply Atlas.good_pi.mpr
    intro k
    exact (Atlas.good_pi.mp (components_good s a hw) j).comp
      (Atlas.regular_of_morphism B.incl x)
  refine ⟨W,a,hw,disk_rank (Z := B.V.X) (B := B.V.A) (z := x) B.b w hgood g hg eg ?_⟩
  filter_upwards [hj,eh] with t ht he
  funext k
  change components s a (B.incl.val.base (g t)) j = t k
  rw [show B.incl.val.base (g t) = _ from he,ht.2]
  exact congrArg t (Subsingleton.elim _ _)


end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.FullRank.ambient_disk
#print axioms KT3.CI.DP.Down.FullRank.member_rank
