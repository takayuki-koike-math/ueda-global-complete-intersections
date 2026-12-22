import DPKPCutKernel

/-! # Restriction of global sections identifies the two base loci -/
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
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry KT3.IdealSequence

namespace Bertini
variable {S T : Stage} {d n : ℕ}

variable (C : Cut S T d)
    (e : S.L.sheaf ≅ FlatIdeal.pull C.i T.L.sheaf)

def traceSection (t : sec T.L.sheaf ⊤) : sec S.L.sheaf ⊤ :=
  e.inv.val.app (op ⊤) (cutMap C t)

theorem trace_map (t : sec T.L.sheaf ⊤) :
    e.hom.val.app (op ⊤) (traceSection C e t) = cutMap C t := by
  change (e.inv ≫ e.hom).val.app (op ⊤) (cutMap C t) = _
  rw [Iso.inv_hom_id]
  rfl

theorem trace_surjective (h : Subsingleton (Serre.Group T.A (Line.trivial T.A).sheaf 1)) :
    Function.Surjective (traceSection C e) := by
  intro u
  obtain ⟨t,ht⟩ := lift_section C h (e.hom.val.app (op ⊤) u)
  refine ⟨t,?_⟩
  change cutMap C t = _ at ht
  rw [traceSection,ht]
  change (e.hom ≫ e.inv).val.app (op ⊤) u = _
  rw [Iso.hom_inv_id]
  rfl

def tracePair (t : sec T.L.sheaf ⊤) : Restricts C
    (Fin.cons C.definingSection (fun _ : Fin 1 => t))
    (fun _ : Fin 1 => traceSection C e t) where
  head := rfl
  line := e
  tail := by
    intro j
    rw [Fin.cons_succ]
    exact trace_map C e t

theorem trace_value (t : sec T.L.sheaf ⊤) {W : Opens T.X} (a : Frame T.L.sheaf W)
    {y : S.X} (hy : C.i.val.base y ∈ W) :
    components (fun _ : Fin 1 => traceSection C e t) ((tracePair C e t).along a) y =
      components (fun _ : Fin 1 => t) a (C.i.val.base y) := by
  funext j
  have hh := (tracePair C e t).tail_value a hy j
  simp only [components,Fin.cons_succ] at hh
  exact hh

theorem trace_vanishes (t : sec T.L.sheaf ⊤) (y : S.X) :
    y ∈ Strict.zeroSet (fun _ : Fin 1 => traceSection C e t) 0 ↔
      C.i.val.base y ∈ Strict.zeroSet (fun _ : Fin 1 => t) 0 := by
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame T.L.rank (C.i.val.base y)
  have ha : y ∈ FlatIdeal.pre C.i W := hw
  rw [Strict.zero_iff _ ((tracePair C e t).along a) ha,trace_value C e t a hw,
    Strict.zero_iff _ a hw]

theorem base_on_cut (h : Subsingleton (Serre.Group T.A (Line.trivial T.A).sheaf 1))
    (y : S.X) : Base T (C.i.val.base y) ↔ Base S y := by
  obtain ⟨a⟩ := restricted_line C
  constructor
  · intro hb u
    obtain ⟨t,rfl⟩ := trace_surjective C a h u
    exact (trace_vanishes C a t y).mpr (hb t)
  intro hb t
  exact (trace_vanishes C a t y).mp (hb _)

theorem same_base (h : Subsingleton (Serre.Group T.A (Line.trivial T.A).sheaf 1))
    (x : T.X) : Base T x ↔ ∃ y : S.X, Base S y ∧ C.i.val.base y = x := by
  constructor
  · intro hx
    obtain ⟨W,hw,⟨a⟩⟩ := slice_frame T.L.rank x
    have hz := (Strict.zero_iff _ a hw 0).mp (hx C.definingSection)
    obtain ⟨y,rfl⟩ := C.zeros _ W a hw
      (funext fun j => by rw [Subsingleton.elim j 0]; exact hz)
    exact ⟨y,(base_on_cut C h y).mp hx,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact (base_on_cut C h y).mpr hy

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.trace_map
#print axioms KT3.CI.DP.Down.Bertini.trace_surjective
#print axioms KT3.CI.DP.Down.Bertini.trace_value
#print axioms KT3.CI.DP.Down.Bertini.trace_vanishes
#print axioms KT3.CI.DP.Down.Bertini.base_on_cut
#print axioms KT3.CI.DP.Down.Bertini.same_base
