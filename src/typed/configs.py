"""Candidate configurations (float) for calibration (N14) and the target (N22)."""
import numpy as np
from itertools import permutations

H14 = 0.45536779516246300350924502372107445741075259468695
E14 = 69.306363296626421258489991276382007864282129573759
H22 = -0.13982321887771067148
E22 = 185.28753614930758204399720699


def config14(h=H14):
    r = np.sqrt(1 - h * h)
    pts = [(0, 0, 1.0), (0, 0, -1.0)]
    for k in range(6):
        pts.append((r * np.cos(k * np.pi / 3), r * np.sin(k * np.pi / 3), h))
    for k in range(6):
        pts.append((r * np.cos(k * np.pi / 3 + np.pi / 6), r * np.sin(k * np.pi / 3 + np.pi / 6), -h))
    return np.array(pts)


def config22(h=H22):
    """T_d candidate: 4 tetrahedral + 6 axis + 12 of type (a,a,h); P pair = +-e_3 first."""
    a = np.sqrt((1 - h * h) / 2)
    signs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    pts = [(0, 0, 1.0), (0, 0, -1.0), (1.0, 0, 0), (-1.0, 0, 0), (0, 1.0, 0), (0, -1.0, 0)]
    for s in signs:
        pts.append(tuple(np.array(s) / np.sqrt(3)))
    for pos in range(3):                      # position of h
        base = [a, a, a]
        base[pos] = h
        for s in signs:
            pts.append(tuple(np.array(base) * np.array(s)))
    X = np.array(pts, dtype=float)
    assert X.shape == (22, 3)
    return X


def refine22():
    """Polish h by 1D Newton on dE/dh (float)."""
    from typed3 import energy
    h = H22
    for _ in range(50):
        d = 1e-6
        e0, ep, em = energy(config22(h)), energy(config22(h + d)), energy(config22(h - d))
        g = (ep - em) / (2 * d)
        H = (ep - 2 * e0 + em) / d ** 2
        h -= g / H
    return h
