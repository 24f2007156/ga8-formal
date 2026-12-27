"""Z3 packing-line assignment model for instance FG-A351867074.

Install: python -m pip install z3-solver
Run:     python model.py
"""
import json
from collections import Counter
from z3 import Int, Or, If, Sum, Optimize, Solver, sat, unsat

INSTANCE = "FG-A351867074"
JOBS = ["J1", "J2", "J3", "J4", "J5", "J6", "J7", "J8", "J9",
        "J10", "J11", "J12", "J13", "J14", "J15", "J16", "J17", "J18"]
LINES = ["M1", "M2", "M3", "M4", "M5", "M6"]
CAPACITY = 4
TARGET = 30
COST_ROWS = [
    [1,7,9,7,12,9], [12,10,3,10,12,7], [11,11,13,11,12,2],
    [11,9,10,9,3,10], [11,8,2,1,10,9], [7,10,8,11,1,9],
    [7,9,7,1,7,9], [7,1,8,12,9,8], [13,3,13,11,12,7],
    [13,1,12,8,10,10], [10,8,12,1,9,11], [11,9,9,7,9,1],
    [13,10,11,1,11,10], [8,13,3,13,10,8], [7,9,9,9,8,3],
    [1,7,7,13,10,10], [13,8,12,1,9,13], [1,11,11,13,10,7],
]
COST = {j: dict(zip(LINES, row)) for j, row in zip(JOBS, COST_ROWS)}
ELIGIBLE = {
    "J1": ["M1", "M5"], "J2": ["M1", "M2", "M3"],
    "J3": ["M4", "M5", "M6"], "J4": ["M2", "M3", "M4", "M5"],
    "J5": ["M3", "M4"], "J6": ["M2", "M5"],
    "J7": ["M2", "M4", "M5", "M6"], "J8": ["M1", "M2", "M4"],
    "J9": ["M2", "M3"], "J10": ["M2", "M3", "M6"],
    "J11": ["M1", "M3", "M4", "M6"], "J12": ["M1", "M6"],
    "J13": ["M2", "M4", "M6"], "J14": ["M2", "M3", "M4"],
    "J15": ["M3", "M5", "M6"], "J16": ["M1", "M3", "M4"],
    # Section G waives Section F; M4 is restored despite the stale export.
    "J17": ["M2", "M3", "M4", "M6"], "J18": ["M1", "M2"],
}
CONFLICTS = [("J1","J2"), ("J5","J7"), ("J1","J13"),
             ("J17","J18"), ("J2","J3")]
PRECEDENCE = [("J18","J13"), ("J10","J11"), ("J13","J6"), ("J1","J9")]

tier = {line: i for i, line in enumerate(LINES, 1)}
x = {job: Int(job) for job in JOBS}
constraints = []

# Exactly one line per job: each job has one integer tier, restricted to clearance.
for job in JOBS:
    constraints.append(Or(*[x[job] == tier[m] for m in ELIGIBLE[job]]))

# Section A: maximum four per line; zero is allowed.
for line in LINES:
    count = Sum([If(x[j] == tier[line], 1, 0) for j in JOBS])
    constraints.append(count <= CAPACITY)
    # Section E2: an equality, not merely a maximum.
    if line == "M1":
        constraints.append(count == 3)

# Section C: separation and Section D: strictly ordered numeric tier.
for a, b in CONFLICTS:
    constraints.append(x[a] != x[b])
for a, b in PRECEDENCE:
    constraints.append(x[a] < x[b])

# Section E is only guidance: deliberately no minimum active-line count.
objective = Sum([If(x[j] == tier[m], COST[j][m], 0)
                 for j in JOBS for m in LINES])

optimizer = Optimize()
optimizer.add(*constraints)
optimizer.minimize(objective)
assert optimizer.check() == sat, "No feasible assignment"
model = optimizer.model()
assignment = {j: LINES[model.eval(x[j]).as_long()-1] for j in JOBS}
value = model.eval(objective).as_long()

# Verify the certificate independent of the optimization model.
loads = Counter(assignment.values())
assert set(assignment) == set(JOBS)
assert all(assignment[j] in ELIGIBLE[j] for j in JOBS)
assert all(loads[m] <= CAPACITY for m in LINES)
assert loads["M1"] == 3
assert all(assignment[a] != assignment[b] for a,b in CONFLICTS)
assert all(tier[assignment[a]] < tier[assignment[b]] for a,b in PRECEDENCE)
assert value == sum(COST[j][m] for j,m in assignment.items())
assert value <= TARGET

# Prove optimality using a second satisfiability check: cheaper is impossible.
proof = Solver()
proof.add(*constraints)
proof.add(objective < value)
assert proof.check() == unsat, "A lower-cost assignment is not ruled out"

print(json.dumps({"assignment": assignment, "objective": value}, indent=2))
print("Verified all reconciled rules; no cheaper feasible assignment exists.")
print("Line loads:", dict(sorted(loads.items())))
