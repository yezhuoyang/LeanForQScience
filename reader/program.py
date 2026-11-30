"""Named, typed evidence nodes in the existing SciIR trace notation."""
from dataclasses import dataclass
import json
import re


ID = r"[a-z][a-z0-9_]*"
DECL = re.compile(rf"  (?:claim|check|observe) ({ID}) : (Conclusion|Theorem|Experiment) = (.+)")
REF = re.compile(rf"  cite ({ID}) : (Theorem|Experiment)Ref = (.+)")


@dataclass
class Node:
    name: str
    kind: str
    lines: list
    refs: list

    def value(self, name, kind):
        values = [line.split(" = ", 1)[1] for line in self.lines
                  if re.match(rf"  [a-z]+ {re.escape(name)} : {re.escape(kind)} = ", line)]
        if len(values) != 1:
            raise ValueError(f"{self.name} needs one {name} of type {kind}")
        value = json.loads(values[0])
        if kind == "Integers":
            valid = isinstance(value, list) and all(type(x) is int for x in value)
        elif kind == "Names":
            valid = isinstance(value, list) and all(isinstance(x, str) for x in value)
        elif kind == "Count":
            valid = type(value) is int and value >= 0
        elif kind in ("Text", "Experiment", "Theorem", "Conclusion"):
            valid = isinstance(value, str)
        else:
            return value
        if not valid:
            raise ValueError(f"{self.name}.{name} must have type {kind}")
        return value


class Program:
    def __init__(self, source):
        blocks = re.split(r"^step ([1-9][0-9]*) ", source, flags=re.MULTILINE)
        self.header = blocks[0].strip()
        self.nodes = {}
        for expected, (number, body) in enumerate(zip(blocks[1::2], blocks[2::2], strict=True), 1):
            lines = body.rstrip().splitlines()
            if int(number) != expected or not isinstance(json.loads(lines[0]), str):
                raise ValueError("Expected consecutively numbered steps with titles")
            decls = [m for line in lines if (m := DECL.fullmatch(line))]
            if len(decls) != 1:
                raise ValueError(f"Step {number} needs one node declaration")
            name, kind, title = decls[0].groups()
            if name in self.nodes or not isinstance(json.loads(title), str):
                raise ValueError(f"Invalid or duplicate node {name}")
            refs = []
            for line in lines:
                if match := REF.fullmatch(line):
                    target = json.loads(match[3])
                    if not isinstance(target, str) or not re.fullmatch(ID, target):
                        raise ValueError(f"Invalid reference in {name}")
                    refs.append((match[2], target))
            self.nodes[name] = Node(name, kind, lines, refs)
        roots = [n.name for n in self.nodes.values() if n.kind == "Conclusion"]
        if len(roots) != 1 or roots[0] != next(iter(self.nodes)):
            raise ValueError("The first step must declare the unique conclusion")
        self.root = roots[0]
        if self.closure(self.root) != set(self.nodes):
            raise ValueError("The program contains evidence unreachable from its conclusion")

    def closure(self, name):
        seen, active = set(), set()

        def visit(key):
            if key in active:
                raise ValueError(f"Cyclic support at {key}")
            if key in seen:
                return
            if key not in self.nodes:
                raise ValueError(f"Unknown node {key}")
            active.add(key)
            for kind, target in self.nodes[key].refs:
                if target not in self.nodes or self.nodes[target].kind != kind:
                    raise ValueError(f"{key} requires {target} to have type {kind}")
                visit(target)
            active.remove(key)
            seen.add(key)

        visit(name)
        return seen
