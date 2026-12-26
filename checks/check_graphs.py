"""Independent finite checks of the three witnesses. Python standard library only.

Run python3 check_graphs.py [path/to/graph.json]. The JSON is used only for
comparison after reconstruction. Universal pebbling statements require the proof.
"""

import argparse
from collections import Counter, deque
from itertools import combinations, product
import json
from pathlib import Path


REFERENCE = Path(__file__).resolve().parents[1] / "data" / "graph.json"
SOURCES = [list(s) for s in product(range(3), range(2), range(2))]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def columns(reduced):
    labels = []
    for terminal, free, mask in product(range(2), range(3), range(8)):
        bits = [int(x) for x in f"{mask:03b}"]
        if reduced and bits[free]:
            continue
        covered = [s for s, (block, row, col) in enumerate(SOURCES)
                   if block == free or bits[block] == (col if terminal else row)]
        labels.append(dict(targets=[terminal], free=free, choices=bits, covers=covered))
    for s in range(12):
        labels.append(dict(targets=[0, 1], free=None, choices=None, covers=[s]))
    signatures = Counter((tuple(lab["targets"]), tuple(lab["covers"])) for lab in labels)
    check(len(signatures) == 36 and all(
        count == (1 if reduced or len(targets) == 2 else 2)
        for (targets, _), count in signatures.items()), "label multiplicities")
    return labels


def build(d, labels):
    # Local index means source, column, or terminal according to physical layer.
    vertices = []
    layers = []
    for layer, width in enumerate([12] + [len(labels)] * d + [2]):
        layers.append(list(range(len(vertices), len(vertices) + width)))
        vertices.extend((layer, x) for x in range(width))

    def adjacent(u, v):
        i, x = vertices[u]
        j, y = vertices[v]
        if i == j:
            return x != y
        if i + 1 != j:
            return False
        if i == 0:
            return x in labels[y]["covers"]
        if j == d + 1:
            return y in labels[x]["targets"]
        return x == y

    edges = [[u, v] for u, v in combinations(range(len(vertices)), 2) if adjacent(u, v)]
    neighbors = [[] for _ in vertices]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    return vertices, layers, edges, neighbors


def distances(neighbors, start):
    dist = [-1] * len(neighbors)
    dist[start] = 0
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in neighbors[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                queue.append(v)
    check(-1 not in dist, f"unreachable from {start}")
    return dist


def missed_sources(labels):
    matrix = []
    for i, x in enumerate(labels):
        for j, y in enumerate(labels):
            if 0 in x["targets"] and 1 in y["targets"]:
                missing = set(range(12)).difference(x["covers"], y["covers"])
                check(missing, f"no missed source for labels {i}, {j}")
                matrix.append([i, j, min(missing)])
    return matrix


def verify(d, reduced, order, edge_count, radius, degree_counts, upper, lower, reference=None):
    labels = columns(reduced)
    width = 36 if reduced else 60
    vertices, layers, edges, neighbors = build(d, labels)
    check(len(labels) == width and len(vertices) == order, "order")
    check(len(edges) == edge_count, "edge count")
    matrix = missed_sources(labels)
    check(len(matrix) == (24 if reduced else 36) ** 2, "label pair count")
    degrees = Counter(map(len, neighbors))
    check(degrees == degree_counts, "degree distribution")
    check(sum(k * n for k, n in degrees.items()) == 2 * edge_count, "degree sum")

    ecc = Counter()
    weights = []
    for u, (layer, x) in enumerate(vertices):
        dist = distances(neighbors, u)
        eccentricity = max(dist)
        ecc[eccentricity] += 1
        if layer == 0:
            expected_degree = 28 if reduced else 44
            expected_ecc = d + 1
            check(all(dist[t] == d + 1 for t in layers[-1]), "source-terminal distance")
            for i, row in enumerate(layers[1:-1], 1):
                check(all(dist[v] == i + (x not in labels[j]["covers"])
                          for j, v in enumerate(row)), "source-column distance")
            # The paper's dual is exactly two to the distance from this source.
            weight = [2 ** a for a in dist]
            check(all(weight[v] <= 2 * weight[w] and weight[w] <= 2 * weight[v]
                      for v, w in edges), "dual edge inequalities")
            check(all(weight[v] == 2 ** (d + 1) for j, v in enumerate(layers[d])
                      if x not in labels[j]["covers"]), "last-move weight")
            weights.append(weight)
        elif layer == d + 1:
            expected_degree = 25 if reduced else 37
            expected_ecc = d + 1
        else:
            private = labels[x]["free"] is None
            down = (1 if private else 8) if layer == 1 else 1
            up = 2 if private and layer == d else 1
            expected_degree = width - 1 + down + up
            expected_ecc = max(layer + 1, d - layer + (1 if private else 2))
        check(len(neighbors[u]) == expected_degree, f"degree at {u}")
        check(eccentricity == expected_ecc, f"eccentricity at {u}")
    check(min(ecc) == radius and max(ecc) == d + 1, "radius or diameter")

    # Include both possibilities for a final move from the opposite terminal.
    # This check uses the actual adjacency lists, independently of label pairs.
    x, y = layers[-1]
    pairs = list(product(neighbors[x], neighbors[y]))
    heavy = 2 ** (d + 1)
    check(len(pairs) == (25 if reduced else 37)**2, "last-move pair count")
    for u, v in pairs:
        check(any(w[u] == w[v] == heavy for w in weights), "common last-move obstruction")
    packets = 2 ** d
    half = 2 * (packets - 1) + order + 1
    check(2 * half <= upper == 4 * (packets - 1) + 3 * order + 1, "packet bounds")
    check(all(2 ** j + 2 ** (d - 1 - j) <= 2 ** (d - 1) + 1
              for j in range(d)), "arm bounds")
    required = 4 * 2 ** (d + 1)

    def charge(piles):
        return max(sum(w[s] * piles[s] for s in layers[0]) for w in weights)

    pile = (required - 1) // 23
    check(charge([pile] * 12) == 23 * pile < required, "uniform dual budget")
    witness = [pile] * 12
    if reference is not None:
        witness = [11397 if row else 11398 for _, row, _ in SOURCES]
        check(charge(witness) == 262143 < required, "sharper dual budget")
        initial = [11200] * 12 + [0] * (order - 12)
        check(upper <= sum(initial) == 134400 and charge(initial) == 257600 < required,
              "original witness")
        expected = dict(order=order, sources=SOURCES, labels=labels, layers=layers,
                        edges=edges, initial=initial, demand={str(t): 1 for t in layers[-1]},
                        missed_source_by_label_pair=matrix)
        actual = json.loads(reference.read_text(encoding="utf-8"))
        check(actual.keys() == expected.keys(), "graph.json keys")
        for field in expected:
            check(json.dumps(actual[field], sort_keys=True) ==
                  json.dumps(expected[field], sort_keys=True), f"graph.json mismatch in {field}")
    check(upper < lower == sum(witness) + 1 and charge(witness) < required, "separation")
    return dict(d=d, reduced=reduced, order=order, edges=len(edges), degrees=degrees,
                eccentricities=ecc, radius=min(ecc), diameter=max(ecc), connected=True,
                label_pairs=len(matrix), predecessor_pairs=len(pairs), dual_weights=len(weights), upper=upper, lower=lower,
                max_charge=charge(witness), required=required)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", nargs="?", type=Path, default=REFERENCE)
    args = parser.parse_args()
    results = [
        verify(15, False, 914, 27925, 9, {37: 2, 44: 12, 61: 840, 62: 12, 68: 48},
               133811, 136771, args.reference),
        verify(14, False, 854, 26095, 8, {37: 2, 44: 12, 61: 780, 62: 12, 68: 48},
               68095, 68377),
        verify(14, True, 518, 9607, 8, {25: 2, 28: 12, 37: 468, 38: 12, 44: 24},
               67087, 68377),
    ]
    print(json.dumps(dict(graph_json_match=True, graphs=results), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
