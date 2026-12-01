"""Stdlib-only DIMACS CNF builder, gate/cardinality encoders, and model verifier."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Mapping, Sequence


@dataclass
class CNF:
    """Mutable DIMACS CNF formula builder with 1-based positive integer variables."""

    num_vars: int = 0
    clauses: list[tuple[int, ...]] = field(default_factory=list)
    comments: list[str] = field(default_factory=list)
    _named_vars: dict[str, int] = field(default_factory=dict)

    def new_var(self, name: str | None = None) -> int:
        """Allocate a fresh 1-based SAT variable."""
        self.num_vars += 1
        var = self.num_vars
        if name is not None:
            if name in self._named_vars:
                raise ValueError(f"Duplicate variable name: {name}")
            self._named_vars[name] = var
        return var

    def var(self, name: str) -> int:
        """Look up a previously named variable."""
        return self._named_vars[name]

    def add_comment(self, text: str) -> None:
        """Attach a DIMACS ``c`` comment line to the header."""
        for line in text.splitlines():
            self.comments.append(line)

    def add_clause(self, lits: Iterable[int]) -> None:
        """Add a clause (non-zero integer literals). Tautologies are dropped."""
        cleaned: list[int] = []
        seen: set[int] = set()
        for lit in lits:
            if lit == 0:
                raise ValueError("Literal 0 is reserved as DIMACS clause terminator")
            if abs(lit) > self.num_vars:
                self.num_vars = abs(lit)
            if -lit in seen:
                return  # Tautological clause
            if lit not in seen:
                seen.add(lit)
                cleaned.append(lit)
        self.clauses.append(tuple(cleaned))

    def add_unit(self, lit: int) -> None:
        self.add_clause((lit,))

    def add_implication(self, a: int, b: int) -> None:
        """Encode ``a -> b``."""
        self.add_clause((-a, b))

    def add_iff(self, a: int, b: int) -> None:
        """Encode ``a <-> b``."""
        self.add_clause((-a, b))
        self.add_clause((a, -b))

    def add_and_gate(self, out: int, a: int, b: int) -> None:
        """Tseitin encoding of ``out <-> (a AND b)``."""
        self.add_clause((-out, a))
        self.add_clause((-out, b))
        self.add_clause((out, -a, -b))

    def add_or_gate(self, out: int, a: int, b: int) -> None:
        """Tseitin encoding of ``out <-> (a OR b)``."""
        self.add_clause((out, -a))
        self.add_clause((out, -b))
        self.add_clause((-out, a, b))

    def add_xor2(self, out: int, a: int, b: int) -> None:
        """Tseitin encoding of ``out <-> (a XOR b)``."""
        self.add_clause((-out, a, b))
        self.add_clause((-out, -a, -b))
        self.add_clause((out, -a, b))
        self.add_clause((out, a, -b))

    def add_at_least_one(self, lits: Sequence[int]) -> None:
        """Encode ``sum(lits) >= 1``."""
        self.add_clause(lits)

    def add_at_most_one_pairwise(self, lits: Sequence[int]) -> None:
        """Pairwise encoding of ``sum(lits) <= 1``."""
        n = len(lits)
        for i in range(n):
            for j in range(i + 1, n):
                self.add_clause((-lits[i], -lits[j]))

    def add_at_most_one_sinz(self, lits: Sequence[int]) -> None:
        """Sinz sequential counter encoding of ``sum(lits) <= 1`` in O(n) clauses."""
        n = len(lits)
        if n <= 1:
            return
        if n <= 4:
            self.add_at_most_one_pairwise(lits)
            return
        s = [self.new_var() for _ in range(n - 1)]
        self.add_clause((-lits[0], s[0]))
        for i in range(1, n - 1):
            self.add_clause((-lits[i], s[i]))
            self.add_clause((-s[i - 1], s[i]))
            self.add_clause((-lits[i], -s[i - 1]))
        self.add_clause((-lits[n - 1], -s[n - 2]))

    def add_exactly_one(self, lits: Sequence[int], *, use_sinz: bool = True) -> None:
        """Encode ``sum(lits) == 1``."""
        self.add_at_least_one(lits)
        if use_sinz:
            self.add_at_most_one_sinz(lits)
        else:
            self.add_at_most_one_pairwise(lits)

    def to_dimacs(self) -> str:
        """Serialize the formula in standard DIMACS CNF format."""
        lines: list[str] = [f"c {c}" for c in self.comments]
        lines.append(f"p cnf {self.num_vars} {len(self.clauses)}")
        for clause in self.clauses:
            if clause:
                lines.append(" ".join(str(x) for x in clause) + " 0")
            else:
                lines.append("0")
        return "\n".join(lines) + "\n"

    def write_dimacs(self, path: Path) -> Path:
        """Write DIMACS CNF text to ``path``."""
        out = Path(path)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(self.to_dimacs(), encoding="utf-8")
        return out


def parse_dimacs_model(output: str) -> dict[int, bool]:
    """Parse ``v ...`` model lines from standard SAT solver output."""
    model: dict[int, bool] = {}
    for line in output.splitlines():
        stripped = line.strip()
        if not stripped.startswith("v ") and stripped != "v":
            continue
        for tok in stripped[1:].split():
            val = int(tok)
            if val == 0:
                continue
            model[abs(val)] = val > 0
    return model


def verify_model(cnf: CNF, model: Mapping[int, bool]) -> bool:
    """Independently check that ``model`` satisfies every clause in ``cnf``."""
    for clause in cnf.clauses:
        satisfied = False
        for lit in clause:
            var = abs(lit)
            if var not in model:
                continue
            val = model[var]
            if (lit > 0 and val) or (lit < 0 and not val):
                satisfied = True
                break
        if not satisfied:
            return False
    return True
