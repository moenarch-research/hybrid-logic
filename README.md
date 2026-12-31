# hybrid-logic

[![CI](https://github.com/moenarch-research/hybrid-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/hybrid-logic/actions/workflows/ci.yml)

Hybrid logic with nominals and the satisfaction operators `@ᵢ`, in Lean 4 on top of Mathlib and [modal-logic](https://github.com/moenarch-research/modal-logic).

## Contents

| Module | What it covers |
| --- | --- |
| [`HybridLogic.Formula`](HybridLogic/Formula.lean) | formulas, models and validity; the laws of `@`; truth depends only on the atoms and nominals that occur; hybrid logic is conservative over modal logic |
| [`HybridLogic.Pure`](HybridLogic/Pure.lean) | pure formulas and the frame conditions that they define; irreflexivity and five other conditions are definable here and not in modal logic |
| [`HybridLogic.Bisimulation`](HybridLogic/Bisimulation.lean) | truth is invariant under hybrid bisimulations; the converse for image-finite models (Hennessy–Milner) |
| [`HybridLogic.StandardTranslation`](HybridLogic/StandardTranslation.lean) | translation into first-order logic, and compactness |
| [`HybridLogic.Hilbert`](HybridLogic/Hilbert.lean) | a Hilbert system with the rules Name and BG, additional axioms, soundness, derived laws, and BG in its form for diamonds |
| [`HybridLogic.Decide`](HybridLogic/Decide.lean) | truth in a finite model, and validity of formulas with finitely many atoms and nominals on a finite frame, are decidable |

A nominal is true at exactly one world, and `@ᵢ φ` says that `φ` is true at the world named `i`. A formula is pure if it has no atoms. The first-order formulas of the translation are those of Mathlib’s `FirstOrder.Language`.

For example:

```lean
theorem defines_irreflexive :
    Defines.{u} (.imp (.nom i) (neg (.diamond (.nom i))) : Formula Atom Nom) Irreflexive

theorem not_modallyDefinable_irreflexive : ¬ ModallyDefinable Atom Irreflexive
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "HybridLogic"
git = "https://github.com/moenarch-research/hybrid-logic"
rev = "v0.1.0"
```

Then `import HybridLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Missing are:

* completeness of the Hilbert system, with or without pure axioms;
* decidability of validity on all frames, and complexity;
* the binder `↓`, quantifiers over nominals, and several modalities;
* the characterisation of hybrid logic as a fragment of first-order logic. Only the direction from bisimulations to equal truth, and its converse for image-finite models, are proved.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* P. Blackburn and B. ten Cate, *Pure extensions, proof rules, and hybrid axiomatics*, Studia Logica 84, 2006
* B. ten Cate, *Model theory for extended modal languages*, PhD thesis, University of Amsterdam, 2005
* C. Areces and B. ten Cate, *Hybrid logics*, in *Handbook of Modal Logic*, 2007
* C. Areces, P. Blackburn and M. Marx, *Hybrid logics: characterization, interpolation and complexity*, The Journal of Symbolic Logic 66, 2001
* R. I. Goldblatt and S. K. Thomason, *Axiomatic classes in propositional modal logic*, 1975
* P. Blackburn, M. de Rijke and Y. Venema, *Modal Logic*, 2001

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
