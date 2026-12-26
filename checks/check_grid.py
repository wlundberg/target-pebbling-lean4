#!/usr/bin/env python3
"""Independent finite checks for the nine-layer, 3 x 3 source grid.

Run python3 -BO check_grid.py. Only the standard library is needed.
The JSON report covers the finite graph, packet budgets and obstruction
certificates. The general statements about arbitrary moves use the proofs.
"""

from collections import Counter, deque
from itertools import combinations, product
import json


D = 9  # Number of interior layers, so Lean's n is D - 1.
MASS = 2159
PILE = 240
INDICES = range(3)
HEIGHTS = range(1, D + 1)
SOURCES = tuple(product(INDICES, repeat=2))
TERMINALS = ("X", "Y")
LABELS = tuple(product("XYP", INDICES))
SITES = tuple(product(HEIGHTS, LABELS))
ENDS = SOURCES + TERMINALS
VERTICES = SOURCES + SITES + TERMINALS


def check(condition, message):
    if not condition:
        raise ValueError(message)


def build():
    graph = {u: set() for u in VERTICES}
    check(len(graph) == len(VERTICES), "vertex identifiers collide")

    def edge(u, v):
        check(u != v and v not in graph[u] and u not in graph[v], "loop or duplicate edge")
        graph[u].add(v)
        graph[v].add(u)

    for layer in [SOURCES, TERMINALS] + [[(h, label) for label in LABELS] for h in HEIGHTS]:
        for u, v in combinations(layer, 2):
            edge(u, v)
    for label in LABELS:
        kind, i = label
        for r, c in SOURCES:
            if (kind == "Y" or i != r) and (kind == "X" or i != c):
                edge((r, c), (1, label))
        for h in range(1, D):
            edge((h, label), (h + 1, label))
        for target in TERMINALS:
            if kind in (target, "P"):
                edge((D, label), target)
    return graph


def distances(graph, root):
    dist = {root: 0}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    check(len(dist) == len(graph), "graph is disconnected")
    return dist


def geometry(graph, dist):
    degrees = Counter(len(row) for row in graph.values())
    eccentricities = Counter(max(row.values()) for row in dist.values())
    directed = sum(map(len, graph.values()))
    check(all(u in graph[v] for u in graph for v in graph[u]), "asymmetric adjacency")
    check(len(graph) == 9 * D + 11 == 92, "order")
    check(directed == 2 * (45 * D + 88) == 986, "edge count")
    check(degrees == {7: 2, 10: 69, 11: 3, 13: 9, 14: 3, 15: 6}, "degree counts")
    check(min(eccentricities) == 6 and max(eccentricities) == D + 1 == 10, "radius or diameter")

    # Read the omitted sources from the graph independently of the connection rule.
    missed = {label: {s for s in SOURCES if (1, label) not in graph[s]} for label in LABELS}
    for i in INDICES:
        check(missed["X", i] == {(i, j) for j in INDICES}, "row incidence")
        check(missed["Y", i] == {(j, i) for j in INDICES}, "column incidence")
        check(missed["P", i] == missed["X", i] | missed["Y", i], "shared incidence")
    for a in TERMINALS:
        neighbors = {(D, (kind, i)) for kind in (a, "P") for i in INDICES}
        check(graph[a] == neighbors | (set(TERMINALS) - {a}), "terminal incidence")

    # Check every distance class against breadth-first search, including the
    # extra step when a lane does not reach a given endpoint directly.
    for s, a in product(SOURCES, TERMINALS):
        check(dist[s][a] == D + 1, "source-terminal distance")
    for layer in (SOURCES, TERMINALS):
        for u, v in combinations(layer, 2):
            check(dist[u][v] == 1, "end clique")
    for h, label in SITES:
        row = dist[h, label]
        for s in SOURCES:
            check(row[s] == h + int(s in missed[label]), "source-site distance")
        for a in TERMINALS:
            check(row[a] == D + 1 - h + int(label[0] not in (a, "P")), "site-terminal distance")
        for k, other in SITES:
            check(row[k, other] == abs(h - k) + int(label != other), "site-site distance")
    return missed, dict(order=len(graph), edges=directed // 2, connected=True,
                        radius=min(eccentricities), diameter=max(eccentricities),
                        degrees=degrees, eccentricities=eccentricities,
                        end_distances=len(SOURCES) * len(TERMINALS))


def routes(graph, dist, missed):
    def route(path, eligible):
        check(len(set(path)) == len(path) == D + 1, "path length or repeated vertex")
        check(all(v in graph[u] for u, v in zip(path, path[1:])), "broken path")
        check(all(min(dist[u][v] for v in path) <= 1 for u in eligible), "pair cannot enter path")

    for s in SOURCES:
        i = next(i for i in INDICES if i not in s)
        route([s] + [(h, ("P", i)) for h in HEIGHTS], VERTICES)
    for a, i in product(TERMINALS, INDICES):
        label = (a, i)
        route([a] + [(h, label) for h in reversed(HEIGHTS)], set(VERTICES) - missed[label])
    for label, u in product(LABELS, VERTICES):
        h = 1 if u in SOURCES else D if u in TERMINALS else u[0]
        check(dist[u][h, label] <= (2 if u in ENDS else 1), "lane entry cost")
    return dict(end_routes=len(SOURCES) + len(TERMINALS) * len(INDICES),
                lane_entries=len(LABELS) * len(VERTICES))


def minimum_packets(costs):
    # For each possible total, minimize the number of packets over all pile
    # sizes. A new pile either has fewer than k pebbles or contributes a packet
    # to the optimum for a total smaller by k, with that pile still available.
    old = [0] + [MASS + 1] * MASS
    for k in costs:
        new = []
        for m in range(MASS + 1):
            best = min(old[max(0, m - k + 1):m + 1])
            new.append(min(best, 1 + new[m - k]) if m >= k else best)
        old = new

    # An independent formula fills all remainders and puts the excess at a
    # vertex of greatest cost. Compare it to the DP at every mass.
    remainder = sum(k - 1 for k in costs)
    biggest = max(costs)
    for m, count in enumerate(old):
        expected = (max(0, m - remainder) + biggest - 1) // biggest
        check(count == expected, f"packet minimum at mass {m}")
    return old[MASS]


def packet_budgets():
    pairs = minimum_packets([2] * len(VERTICES))
    lane_tokens = minimum_packets([2] * len(SITES) + [4] * len(ENDS))
    check((pairs, lane_tokens) == (1034, 512), "minimum packet counts")
    half = 2 ** D
    check(pairs >= 2 * half and lane_tokens >= half, "insufficient packets")

    # Group all flexible pairs with group zero. The two lighter groups go
    # to opposite lanes. The heaviest group fills both remaining capacities.
    triples = 0
    for x in range(2 * half + 1):
        for y in range(2 * half + 1 - x):
            a, b, c = sorted((x, y, 2 * half - x - y))
            check(b <= half and (half - a) + (half - b) == c, "pair split")
            triples += 1
    check(triples == (2 * half + 1) * (2 * half + 2) // 2, "triple count")
    q = D - 1
    arms = 0
    for j in range(q + 1):
        for left in range(2 ** q + 1):
            right = 2 ** q - left
            check(left >= 2 ** j or right >= 2 ** (q - j), "two-arm split")
            arms += 1
    return dict(pairs=pairs, lane_tokens=lane_tokens, triples=triples, arm_splits=arms)


def obstruction(graph, dist, missed):
    weights = {}
    directed_checks = 0
    for s in SOURCES:
        w = {t: 1 if t == s else 2 for t in SOURCES}
        w.update({(h, label): 2 ** (h + int(s in missed[label])) for h, label in SITES})
        w.update({a: 2 ** (D + 1) for a in TERMINALS})
        check(all(w[u] == 2 ** dist[s][u] for u in graph), "weight-distance identity")
        for u in graph:
            for v in graph[u]:
                check(w[v] <= 2 * w[u], "edge weight")
                directed_checks += 1
        check(sum(PILE * w[t] for t in SOURCES) == 4080, "losing-board weight")
        weights[s] = w

    # For an arrival from the other terminal, any omitted coordinate works.
    # Otherwise the arriving lane specifies a missed row or column.
    heavy = 2 ** (D + 1)
    pairs = 0
    for u, v in product(graph["X"], graph["Y"]):
        i = 0 if u == "Y" else u[1][1]
        j = 0 if v == "X" else v[1][1]
        w = weights[i, j]
        check(w[u] == w[v] == heavy, "common missed source for last moves")
        pairs += 1
    check(pairs == 49 and directed_checks == 9 * 986, "obstruction check count")
    required = 4 * heavy
    charge = 17 * PILE
    check(charge == 4080 < required == 4096, "obstruction")
    return dict(dual_weights=len(weights), directed_edge_checks=directed_checks,
                predecessor_pairs=pairs, max_charge=charge, required=required)


def main():
    graph = build()
    dist = {v: distances(graph, v) for v in VERTICES}
    missed, report = geometry(graph, dist)
    report.update(routes(graph, dist, missed))
    report.update(packet_budgets())
    report.update(obstruction(graph, dist, missed))
    upper = 2 ** (D + 2) + 9 * D + 30
    lower = 9 * ((2 ** (D + 3) - 1) // 17) + 1
    check(upper == MASS < lower == len(SOURCES) * PILE + 1 == 2161, "threshold arithmetic")
    report.update(d=D, upper=upper, lower=lower, pile=PILE, losing_mass=len(SOURCES) * PILE)
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
