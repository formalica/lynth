#!/usr/bin/env python3
"""Generate seeded Lean scalar compositions and check them by exhaustive search.

The generated source uses only the consumer facade and default proof budgets.
Expected answers are calculated by a separate Python interpreter over all four
source inputs. No generated expression or seed is known to the solver.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import random


@dataclass(frozen=True)
class Term:
    operation: str
    arguments: tuple[Term, ...] = ()
    value: int = 0

    def source(self, signed: bool) -> str:
        args = [arg.source(signed) for arg in self.arguments]
        match self.operation:
            case "literal":
                return f"({self.value})"
            case "choice":
                return "(choice.val : Int)" if signed else "choice.val"
            case "lookup":
                return "(weights choice)"
            case "if":
                return f"(if {args[0]} < {args[1]} then {args[2]} else {args[3]})"
            case "power":
                return f"({args[0]} ^ {self.value})"
            case "and" | "or" | "xor":
                primitive = {"and": "land", "or": "lor", "xor": "xor"}[self.operation]
                return f"(Nat.{primitive} {args[0]} {args[1]})"
            case _:
                return f"({args[0]} {self.operation} {args[1]})"

    def evaluate(self, weights: list[int], choice: int, signed: bool) -> int:
        args = [arg.evaluate(weights, choice, signed) for arg in self.arguments]
        match self.operation:
            case "literal":
                return self.value
            case "choice":
                return choice
            case "lookup":
                return weights[choice]
            case "if":
                return args[2] if args[0] < args[1] else args[3]
            case "power":
                return args[0] ** self.value
            case "+":
                return args[0] + args[1]
            case "-":
                value = args[0] - args[1]
                return value if signed else max(value, 0)
            case "*":
                return args[0] * args[1]
            case "/":
                if args[1] == 0:
                    return 0
                remainder = args[0] % abs(args[1])
                return (args[0] - remainder) // args[1]
            case "%":
                return args[0] % abs(args[1]) if args[1] else args[0]
            case "and":
                return args[0] & args[1]
            case "or":
                return args[0] | args[1]
            case "xor":
                return args[0] ^ args[1]
            case _:
                raise ValueError(self.operation)


def generate(rng: random.Random, depth: int, signed: bool) -> Term:
    if depth == 0 or rng.randrange(5) == 0:
        operation = rng.choice(["lookup", "choice", "literal"])
        return Term(operation, value=rng.randrange(-3 if signed else 0, 5))
    operations = ["+", "-", "*", "/", "%", "if", "power"]
    if not signed:
        operations += ["and", "or", "xor"]
    operation = rng.choice(operations)
    arity = 4 if operation == "if" else 1 if operation == "power" else 2
    return Term(operation, tuple(generate(rng, depth - 1, signed) for _ in range(arity)),
                value=rng.randrange(4))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--count", type=int, default=24)
    parser.add_argument("--depth", type=int, default=3)
    parser.add_argument("--progress", action="store_true")
    parser.add_argument("--output", type=Path, required=True)
    options = parser.parse_args()
    if options.count < 1 or options.depth < 0:
        parser.error("count must be positive and depth must be nonnegative")
    rng = random.Random(options.seed)
    lines = ["module", "import Lynth", "namespace GeneratedCompositions", ""]
    checks = 0
    for number in range(options.count):
        signed = number % 2 == 1
        scalar = "Int" if signed else "Nat"
        # Every generated formula exercises a symbolic lookup, even when the
        # random subtree happens to be constant or its branches coincide.
        term = Term("+", (Term("lookup"), generate(rng, options.depth, signed)))
        expression, solver = f"expression{number}", f"solver{number}"
        lines += [
            f"private def {expression} (weights : Fin 4 → {scalar}) (choice : Fin 4) :",
            f"    {scalar} := {term.source(signed)}",
            f"private def {solver} (weights : Fin 4 → {scalar}) (target : {scalar}) :",
            f"    {{ choice : Fin 4 // {expression} weights choice = target }} ⊕'",
            f"    (∀ choice : Fin 4, ¬ {expression} weights choice = target) := by lynth",
        ]
        if options.progress:
            lines += ["run_meta do", "  let stamp ← IO.monoMsNow",
                      f'  IO.eprintln s!"Compiled expression block {number} ms={{stamp}}"',
                      "  (← IO.getStderr).flush"]
        for _ in range(2):
            weights = [rng.choice([-64, -3, -1, 0, 1, 2, 7, 64] if signed
                                  else [0, 1, 2, 3, 7, 64]) for _ in range(4)]
            outputs = [term.evaluate(weights, i, signed) for i in range(4)]
            targets = sorted(set(outputs + [max(outputs) + 1]))
            function = "(fun i => match i.val with " + " ".join(
                f"| {i} => ({value})" for i, value in enumerate(weights[:3]))
            function += f" | _ => ({weights[3]}))"
            for target in targets:
                matches = [str(i) for i, result in enumerate(outputs) if result == target]
                condition = " ∨ ".join(f"value.val.val = {i}" for i in matches) or "False"
                binder = "value" if matches else "_"
                if options.progress:
                    lines += [f'run_meta do IO.eprintln "Checking block {number}, '
                              f'case {checks}"; (← IO.getStderr).flush']
                lines += [
                    f"#guard match {solver} {function} ({target}) with",
                    f"  | .inl {binder} => {condition}",
                    f"  | .inr _ => {'False' if matches else 'True'}",
                ]
                checks += 1
        if options.progress:
            lines += ["run_meta do", "  let stamp ← IO.monoMsNow",
                      f'  IO.eprintln s!"Completed expression block {number} ms={{stamp}}"',
                      "  (← IO.getStderr).flush"]
        lines.append("")
    lines += ["end GeneratedCompositions", ""]
    options.output.write_text("\n".join(lines))
    print(f"Generated {options.count} expressions and {checks} exhaustive checks "
          f"(seed {options.seed}, depth {options.depth}) in {options.output}")


if __name__ == "__main__":
    main()
