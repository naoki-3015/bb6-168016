#!/usr/bin/env python3
"""Machine-side harness for Phase 79 of the #168016 Rocq
mechanisation: the THIRTY-THIRD descent (TAIL2_END33 at
TOP32, j >= 77683979725726).  Same machinery as hsim78.py
(itself from hsim50-65): expand/check_chain/front_check
operate on RLE-encoded stacks.

Setting: the front takes TOP32(j, b) -- HB TOP32F 53051626465216 1
77683979725723 W -- through sTUP, hGRIND_even 38841989862859, TUP2_1,
TDN, sTUP to GRIND33 (HC F33 77683979725722 3 2 W), F33 =
(53051626465216,) + TOP32F, and DIPGRIND (77683979725722, 2*j33)
descends to the CASCADE79 initial config HC F33 0 3 2
(SP(77683979725722) ++ W), W = ((2*j33, 2), (1, 1)) + SP(b - 1),
j33 = j - 77683979725725.  CASCADE79 (17 steps, uniform in
beta modulo the tail) lands at TOP33 -- HB TOP33F
110523173716183 1 155367959451451 W.  The TOP33 frame SHRINKS to
23 blocks against TOP32's 24.
Closings at TOP33, by r33 = 2*j33:
  * r33 = 2: TRANS2_1 + CASCADE_POPFIN onto HB
    [(110523173716184); TOP33F] (155367959451451 + b) 1 (2b + 1) [].
  * r33 = 4: TUP + hGRIND_even 77683979725723 + TRANS2_2 +
    CASCADE_POPFIN onto HB [155367959451451; 110523173716183;
    TOP33F] (b + 2) 1 (2b + 1) [].
  * r33 = 6: TUP + hGRIND_even 77683979725723 + TUP2_1 + TDN +
    TRANS2_1 + CASCADE_POPFIN onto the same frame with
    A = b + 4.
  * 8 <= r33 <= 310735918902902 (band 33): sTUP + hGRIND_even
    77683979725723 + TUP2_1 + TDN + sTUP + CLEANG_even at
    counter 77683979725722, then TRANS2_1 + CASCADE_POPFIN
    onto the same frame with A = r33 + b - 2.
  * r33 >= 310735918902904 (the thirty-fourth fence): GRIND34 --
    HC F34 77683979725722 3 2 ((r33 - 6, 2) :: W), F34 =
    (110523173716183,) + TOP33F -- and DIPGRIND (77683979725722,
    r33 - 310735918902902) descends a thirty-fourth time: the
    residual TAIL2_END34 (Grind47p.v).

Parts 1/1b/1c are NOT executed by this file (Phase 60-78
pattern): Part 2 (TOP33 finals) and Part 3 (the
thirty-fourth fence, at classify granularity -- the
Phase 61-78 deviation, documented in the status file) live
in phase79-work/finals79.py and finals79-fence2.py; the
primitive-step audit is Part 4 of finals79.py.
"""
import sys
sys.path.insert(0, '/home/hatch/workspace/busy-beaver/rocq')
sys.path.insert(0, '/home/hatch/workspace/busy-beaver/phase79-work')
import hsim50
import hsim55
from hsim55 import lemmastep, _matches, norm
from rle_classify import classify_rle

TOP32F = (10106216237377, 2233776158023, 1436775402621,
          241220104986, 57312779671, 31696360192, 3093764430,
          428538070, 103525467, 55903909, 14145339, 8464461,
          1652227, 1008179, 138633, 87682, 15090, 2233, 1376,
          163, 73, 48, 5)
TOP33F = (22446208632779, 11542991639998, 241220104986,
          57312779671, 31696360192, 3093764430, 428538070,
          103525467, 55903909, 14145339, 8464461, 1652227,
          1008179, 138633, 87682, 15090, 2233, 1376, 163, 73,
          48, 5)
S33 = 110523173716183
SH33 = 155367959451451
F33 = (53051626465216,) + TOP32F
F34 = (S33,) + TOP33F


def SP(n):
    return ((1, 2),) * n


def W(r33, b):
    return ((r33, 2), (1, 1)) + SP(b - 1)


def TOP32(j, b):
    return ('B', TOP32F, 53051626465216, 1, 77683979725723, W(2 * j, b), 1)


CASCADE79_WPS = [
    ('C', (2233776158023, 1436775402621, 241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 10106216237376, 53051626465214, 2, (('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # P PX2A
    ('C', (2233776158023, 1436775402621, 241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 10106216237375, 1, 2, (('P', 53051626465212, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # P PUSH
    ('B', (2233776158023, 1436775402621, 241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 10106216237375, 1, 4, (('P', 53051626465212, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # P TDN
    ('C', (2233776158023, 1436775402621, 241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 10106216237375, 3, 2, (('P', 53051626465210, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # sTUP
    ('C', (2233776158023, 1436775402621, 241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 0, 3, 2, (('R', 10106216237375), ('P', 32839193990460, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # DIPGRIND 10106216237375 32839193990460
    ('C', (241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 1436775402620, 2233776158021, 2, (('P', 1, 1), ('R', 10106216237377), ('P', 32839193990460, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # P PX2A
    ('B', (241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 1436775402620, 1, 2233776158024, (('P', 1, 1), ('R', 10106216237377), ('P', 32839193990460, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # hGRIND 1116888079009
    ('B', (241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 1436775402621, 1, 2233776158025, (('R', 10106216237377), ('P', 32839193990460, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # P POP
    ('B', (241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 11542991639998, 1, 22446208632779, (('P', 32839193990460, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # M pop12 (10106216237377,)
    ('C', (241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 11542991639998, 22446208632778, 2, (('P', 32839193990458, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # sTUP
    ('B', (241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 11542991639997, 1, 22446208632778, (('P', 2, 2), ('P', 32839193990458, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # hGRIND_even 11223104316387
    ('C', (11542991639998, 241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 22446208632778, 1, 2, (('P', 32839193990456, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # P TUP2_1
    ('B', (11542991639998, 241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 22446208632778, 1, 4, (('P', 32839193990456, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # P TDN
    ('C', (11542991639998, 241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 22446208632778, 3, 2, (('P', 32839193990454, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # sTUP
    ('B', (11542991639998, 241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 22446208632778, 1, 32839193990458, (('P', 2, 2), ('P', 1, 1), ('R', 77683979725724), 'W'), 1),  # CLEANG_even 16419596995226
    ('B', (22446208632779, 11542991639998, 241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 32839193990459, 1, 3, (('R', 77683979725724), 'W'), 1),  # P TRANS2_1
    ('B', (22446208632779, 11542991639998, 241220104986, 57312779671, 31696360192, 3093764430, 428538070, 103525467, 55903909, 14145339, 8464461, 1652227, 1008179, 138633, 87682, 15090, 2233, 1376, 163, 73, 48, 5), 110523173716183, 1, 155367959451451, ('W',), 1),  # M pop12 (77683979725724,)
]


def expand(items, w):
    out = []
    for it in items:
        if it == 'W':
            out.extend(w)
        elif it[0] == 'R':
            out.extend(SP(it[1]))
        else:
            out.append((it[1], it[2]))
    return tuple(out)


def expand_cfg(cfg, w):
    st, pb, A, g0, s, items, G = cfg
    return (st, pb, A, g0, s, expand(items, w), G)





def check_chain(j, b, cap=120000000):
    """check_chain with lazy waypoint expansion (the Phase 56
    scale forbids materialising the whole chain).  Matching,
    skip recording and lemmastep replay verification are
    hsim55's, verbatim in behaviour."""
    rle = waypoints_rle(j, b)
    w = W(2 * (j - 77683979725725), b)
    N = len(rle)
    cache = {}

    def target(k):
        if k not in cache:
            if len(cache) > 24:
                cache.clear()
            cache[k] = norm(expand_cfg(rle[k], w))
        return cache[k]

    pos = -1
    status = fin = None
    used = set()
    src = TOP32(j, b)
    anchor = norm(src)
    skips = []  # (anchor, [skipped waypoints], landing)
    for rec in swalk(src, max_steps=cap):
        if isinstance(rec, tuple) and rec and rec[0] == 'STATUS':
            status, fin, used = rec[1], rec[2], rec[3]
            break
        if pos + 1 < N:
            if _matches(rec, target(pos + 1)):
                pos += 1
                anchor = target(pos)
            else:
                for k in range(pos + 2, min(pos + 9, N)):
                    if _matches(rec, target(k)):
                        skips.append((anchor,
                                      [target(t)
                                       for t in range(pos + 1, k)],
                                      target(k)))
                        pos = k
                        anchor = target(pos)
                        break
    assert pos == N - 1, \
        'j=%d b=%d: waypoint %d missing: %s' \
        % (j, b, pos + 1, fmt(target(pos + 1)))
    for (anchor, skipped, landing) in skips:
        targets = skipped + [landing]
        ti = 0
        cfg = anchor
        steps = 0
        while ti < len(targets) and steps < 200000:
            hit = lemmastep(cfg)
            assert hit is not None and hit[1] is not None, \
                ('verify replay unmatched', cfg)
            cfg = hit[1]
            steps += 1
            if norm(cfg) == targets[ti]:
                ti += 1
        assert ti == len(targets), \
            'j=%d b=%d: skipped waypoint not verified: %s' \
            % (j, b, fmt(targets[ti]))
    return status, fin, pos, used



def front_check(j, b):
    """The front segment TOP32(j, b) -> DIP33 spine (waypoints
    0..5), with check_chain's skip recording + lemmastep
    replay verification and early exit at the spine."""
    rle = waypoints_rle(j, b)
    w = W(2 * (j - 77683979725725), b)
    pts = [norm(expand_cfg(c, w)) for c in rle[:6]]
    pos = -1
    anchor = norm(TOP32(j, b))
    skips = []
    for rec in swalk(TOP32(j, b), max_steps=20000000):
        if isinstance(rec, tuple) and rec and rec[0] == 'STATUS':
            break
        if pos + 1 < len(pts):
            if _matches(rec, pts[pos + 1]):
                pos += 1
                anchor = pts[pos]
            else:
                for k in range(pos + 2, min(pos + 9, len(pts))):
                    if _matches(rec, pts[k]):
                        skips.append((anchor, pts[pos + 1:k],
                                      pts[k]))
                        pos = k
                        anchor = pts[pos]
                        break
        if pos == len(pts) - 1:
            break
    assert pos == len(pts) - 1, \
        'front j=%d b=%d: waypoint %d missing' % (j, b, pos + 1)
    for (a0, skipped, landing) in skips:
        targets = skipped + [landing]
        ti = 0
        cfg = a0
        steps = 0
        while ti < len(targets) and steps < 200000:
            hit = lemmastep(cfg)
            assert hit is not None and hit[1] is not None, \
                ('front replay unmatched', cfg)
            cfg = hit[1]
            steps += 1
            if norm(cfg) == targets[ti]:
                ti += 1
        assert ti == len(targets), \
            'front j=%d b=%d: skipped waypoint not verified' \
            % (j, b)




















def waypoints_rle(j, b):
    """The full asserted waypoint chain TOP32 -> ... -> TOP33
    (plus the r33 = 2 / 4 / 6 and band closing waypoints), in
    run-length form.  Kept unexpanded -- at this phase's scale
    one expanded chain is ~155368 TB of tuples."""
    j33 = j - 77683979725725
    tail = (('P', 1, 1), ('R', b - 1))
    pts = []
    pts.append(('C', TOP32F, 53051626465216, 77683979725722, 2,
                (('P', 2 * j - 2, 2),) + tail, 1))
    pts.append(('B', TOP32F, 53051626465215, 1, 77683979725722,
                (('P', 2, 2), ('P', 2 * j - 2, 2)) + tail, 1))
    pts.append(('C', F33, 77683979725722, 1, 2,
                (('P', 2 * j - 4, 2),) + tail, 1))
    pts.append(('B', F33, 77683979725722, 1, 4,
                (('P', 2 * j - 4, 2),) + tail, 1))
    pts.append(('C', F33, 77683979725722, 3, 2,
                (('P', 2 * j - 6, 2),) + tail, 1))
    pts.append(('C', F33, 0, 3, 2, (('R', 77683979725722), 'W'), 1))
    pts.extend(CASCADE79_WPS)
    if j33 == 1:
        pts.append(('B', (S33 + 1,) + TOP33F, SH33 + 1, 1, 3,
                    (('R', b - 1),), 1))
    elif j33 == 2:
        pts.append(('C', TOP33F, S33, SH33 - 1, 2,
                    (('P', 2, 2), ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('B', TOP33F, S33 - 1, 1, SH33 - 1,
                    (('P', 2, 2), ('P', 2, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('B', (SH33, S33) + TOP33F, 3, 1, 3,
                    (('R', b - 1),), 1))
    elif j33 == 3:
        pts.append(('C', TOP33F, S33, SH33 - 1, 2,
                    (('P', 4, 2), ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('B', TOP33F, S33 - 1, 1, SH33 - 1,
                    (('P', 2, 2), ('P', 4, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('C', F34, SH33 - 1, 1, 2,
                    (('P', 2, 2), ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('B', F34, SH33 - 1, 1, 4,
                    (('P', 2, 2), ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('B', (SH33, S33) + TOP33F, 5, 1, 3,
                    (('R', b - 1),), 1))
    else:
        pts.append(('C', TOP33F, S33, SH33 - 1, 2,
                    (('P', 2 * j33 - 2, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('B', TOP33F, S33 - 1, 1, SH33 - 1,
                    (('P', 2, 2), ('P', 2 * j33 - 2, 2),
                     ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('C', F34, SH33 - 1, 1, 2,
                    (('P', 2 * j33 - 4, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('B', F34, SH33 - 1, 1, 4,
                    (('P', 2 * j33 - 4, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('C', F34, SH33 - 1, 3, 2,
                    (('P', 2 * j33 - 6, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('B', F34, SH33 - 1, 1, 2 * j33 - 2,
                    (('P', 2, 2), ('P', 1, 1), ('R', b - 1)), 1))
    return pts


def TOP33(j33, b):
    return ('B', TOP33F, S33, 1, SH33, W(2 * j33, b), 1)


def main():
    print('hsim79: Parts 1/1b/1c are not executed by this file '
          '(Phase 60-78 pattern).')
    print('Run phase79-work/finals79.py (Parts 2 + 4) and '
          'phase79-work/finals79-fence2.py (Part 3).')


if __name__ == '__main__':
    main()
