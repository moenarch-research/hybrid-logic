/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import HybridLogic.Formula
public import Mathlib.Data.Set.Finite.Basic

/-!
# Bisimulations for hybrid logic

A hybrid bisimulation is a bisimulation in the sense of modal logic that also respects names:
related worlds have the same nominals, and the two worlds with the same name are related. The last
condition makes the operators `@ᵢ` invariant. Areces and ten Cate (2007) also ask
that the relation is not empty. This follows from the last condition if there is a nominal, and it
is not needed here.

## Main definitions

* `HybridLogic.Bisimulation`: hybrid bisimulations between two models.

## Main statements

* `HybridLogic.Bisimulation.holds_iff`: hybrid formulas are invariant under hybrid bisimulations.
* `HybridLogic.bisimulation_of_imageFinite`: if every world of both models sees finitely many
  worlds, then having the same true formulas is a hybrid bisimulation, once it relates some pair of
  worlds (Hennessy–Milner).

## References

* C. Areces, P. Blackburn and M. Marx, *Hybrid logics: characterization, interpolation and
  complexity*, Journal of Symbolic Logic 66, 2001
* C. Areces and B. ten Cate, *Hybrid logics*, in *Handbook of Modal Logic*, 2007
* P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, 2001, section 2.2
-/

@[expose] public section

universe u u' v w

namespace HybridLogic

variable {World : Type u} {World' : Type u'} {Atom : Type v} {Nom : Type w}

/-- `Z` is a hybrid bisimulation between the models `M` and `N`. -/
structure Bisimulation (M : Model World Atom Nom) (N : Model World' Atom Nom)
    (Z : World → World' → Prop) : Prop where
  /-- Related worlds satisfy the same atoms. -/
  atom : ∀ {w w'}, Z w w' → ∀ a, M.val w a ↔ N.val w' a
  /-- Related worlds have the same names. -/
  nom : ∀ {w w'}, Z w w' → ∀ i, w = M.nom i ↔ w' = N.nom i
  /-- Worlds with the same name are related. -/
  named : ∀ i, Z (M.nom i) (N.nom i)
  /-- Every step in `M` is matched in `N`. -/
  forth : ∀ {w w' v}, Z w w' → M.frame.access w v → ∃ v', N.frame.access w' v' ∧ Z v v'
  /-- Every step in `N` is matched in `M`. -/
  back : ∀ {w w' v'}, Z w w' → N.frame.access w' v' → ∃ v, M.frame.access w v ∧ Z v v'

variable {M : Model World Atom Nom} {N : Model World' Atom Nom} {Z : World → World' → Prop}

/-- **Invariance.** Related worlds satisfy the same hybrid formulas. -/
theorem Bisimulation.holds_iff (hZ : Bisimulation M N Z) {w : World} {w' : World'} (h : Z w w')
    (φ : Formula Atom Nom) : Holds M w φ ↔ Holds N w' φ := by
  induction φ generalizing w w' with
  | atom a => exact hZ.atom h a
  | nom i => exact hZ.nom h i
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ h) (ih₂ h)
  | box φ ih =>
    constructor
    · intro hφ v' hv'
      obtain ⟨v, hv, hvv'⟩ := hZ.back h hv'
      exact (ih hvv').mp (hφ v hv)
    · intro hφ v hv
      obtain ⟨v', hv', hvv'⟩ := hZ.forth h hv
      exact (ih hvv').mpr (hφ v' hv')
  | diamond φ ih =>
    constructor
    · rintro ⟨v, hv, hφ⟩
      obtain ⟨v', hv', hvv'⟩ := hZ.forth h hv
      exact ⟨v', hv', (ih hvv').mp hφ⟩
    · rintro ⟨v', hv', hφ⟩
      obtain ⟨v, hv, hvv'⟩ := hZ.back h hv'
      exact ⟨v, hv, (ih hvv').mpr hφ⟩
  | sat i φ ih => exact ih (hZ.named i)

/-- The converse of a bisimulation is a bisimulation. -/
theorem Bisimulation.symm (hZ : Bisimulation M N Z) : Bisimulation N M fun w' w => Z w w' where
  atom h a := (hZ.atom h a).symm
  nom h i := (hZ.nom h i).symm
  named := hZ.named
  forth h hv := hZ.back h hv
  back h hv := hZ.forth h hv

/-- Two worlds satisfy the same hybrid formulas. -/
def Equivalent (M : Model World Atom Nom) (N : Model World' Atom Nom) (w : World) (w' : World') :
    Prop :=
  ∀ φ : Formula Atom Nom, Holds M w φ ↔ Holds N w' φ

/-- Hybrid equivalence of pointed models is symmetric. -/
theorem Equivalent.symm {w : World} {w' : World'} (h : Equivalent M N w w') :
    Equivalent N M w' w :=
  fun φ => (h φ).symm

/-- A step from one of two equivalent worlds is matched at the other, if the other world sees only
finitely many worlds. -/
theorem Equivalent.exists_step {w : World} {w' : World'} (h : Equivalent M N w w')
    (hfin : {v' | N.frame.access w' v'}.Finite) {v : World} (hv : M.frame.access w v) :
    ∃ v', N.frame.access w' v' ∧ Equivalent M N v v' := by
  by_contra hno
  push Not at hno
  -- For every finite set of worlds seen from `w'`, one formula true at `v` fails at all of them.
  have key : ∀ A : Set World', A.Finite → A ⊆ {v' | N.frame.access w' v'} →
      ∃ φ : Formula Atom Nom, Holds M v φ ∧ ∀ v' ∈ A, ¬ Holds N v' φ := by
    intro A hA
    induction A, hA using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨.verum, holds_verum M v, by simp⟩
    | @insert x A _ _ ih =>
      intro hsub
      obtain ⟨φ, hφ, hA⟩ := ih ((Set.subset_insert _ _).trans hsub)
      obtain ⟨ψ, hψ, hx⟩ : ∃ ψ : Formula Atom Nom, Holds M v ψ ∧ ¬ Holds N x ψ := by
        have := hno x (hsub (Set.mem_insert _ _))
        simp only [Equivalent, not_forall] at this
        obtain ⟨ψ, hψ⟩ := this
        by_cases hv : Holds M v ψ
        · exact ⟨ψ, hv, fun hx => hψ (iff_of_true hv hx)⟩
        · exact ⟨ψ.neg, hv, fun hx => hψ (iff_of_false hv hx)⟩
      refine ⟨φ.conj ψ, (holds_conj ..).mpr ⟨hφ, hψ⟩, ?_⟩
      rintro y (rfl | hy) hc
      exacts [hx ((holds_conj ..).mp hc).2, hA y hy ((holds_conj ..).mp hc).1]
  obtain ⟨φ, hφ, hall⟩ := key _ hfin subset_rfl
  obtain ⟨v', hv', hφ'⟩ := (h (.diamond φ)).mp ⟨v, hv, hφ⟩
  exact hall v' hv' hφ'

/-- **Hennessy–Milner theorem for hybrid logic.** Suppose that every world of both models sees only
finitely many worlds. If some world of `M` and some world of `N` satisfy the same formulas, then
having the same true formulas is a hybrid bisimulation. -/
theorem bisimulation_of_imageFinite (hM : ∀ w, {v | M.frame.access w v}.Finite)
    (hN : ∀ w, {v | N.frame.access w v}.Finite) (h : ∃ w w', Equivalent M N w w') :
    Bisimulation M N (Equivalent M N) where
  atom h a := h (.atom a)
  nom h i := h (.nom i)
  named i := let ⟨_, _, h⟩ := h; fun φ => h (.sat i φ)
  forth h hv := h.exists_step (hN _) hv
  back h hv := let ⟨v, hv, h'⟩ := h.symm.exists_step (hM _) hv; ⟨v, hv, h'.symm⟩

end HybridLogic
