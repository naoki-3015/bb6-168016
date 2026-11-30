#!/usr/bin/env python3
"""Machine-side harness for Phase 73 of the #168016 Rocq
mechanisation: the TWENTY-SEVENTH descent (TAIL2_END27 at
TOP26, j >= 904006860904).  Same machinery as hsim72.py
(itself from hsim50-65): expand/check_chain/front_check
operate on RLE-encoded stacks.

Setting: the front takes TOP26(j, b) -- HB TOP26F 658375001412 1
904006860901 W -- through sTUP, hGRIND_even 452003430448, TUP2_1,
TDN, sTUP to GRIND27 (HC F27 904006860900 3 2 W), F27 =
(658375001412,) + TOP26F, and DIPGRIND (904006860900, 2*j27)
descends to the CASCADE73 initial config HC F27 0 3 2
(SP(904006860900) ++ W), W = ((2*j27, 2), (1, 1)) + SP(b - 1),
j27 = j - 904006860903.  CASCADE73 (17 steps, uniform in
beta modulo the tail) lands at TOP27 -- HB TOP27F
1270499756129 1 1808013721807 W.  The TOP27 frame SHRINKS to
19 blocks against TOP26's 20.
Closings at TOP27, by r27 = 2*j27:
  * r27 = 2: TRANS2_1 + CASCADE_POPFIN onto HB
    [(1270499756130); TOP27F] (1808013721807 + b) 1 (2b + 1) [].
  * r27 = 4: TUP + hGRIND_even 904006860901 + TRANS2_2 +
    CASCADE_POPFIN onto HB [1808013721807; 1270499756129;
    TOP27F] (b + 2) 1 (2b + 1) [].
  * r27 = 6: TUP + hGRIND_even 904006860901 + TUP2_1 + TDN +
    TRANS2_1 + CASCADE_POPFIN onto the same frame with
    A = b + 4.
  * 8 <= r27 <= 3616027443618 (band 27): sTUP + hGRIND_even
    904006860901 + TUP2_1 + TDN + sTUP + CLEANG_even at
    counter 1808013721806, then TRANS2_1 + CASCADE_POPFIN
    onto the same frame with A = r27 + b - 2.
  * r27 >= 3616027443620 (the twenty-eighth fence): GRIND28 --
    HC F28 1808013721806 3 2 ((r27 - 6, 2) :: W), F28 =
    (1270499756129,) + TOP27F -- and DIPGRIND (1808013721806,
    r27 - 3616027443618) descends a twenty-eighth time: the
    residual TAIL2_END28 (Grind41p.v).

Parts 1/1b/1c are NOT executed by this file (Phase 60-72
pattern): Part 2 (TOP27 finals) and Part 3 (the
twenty-eighth fence, at classify granularity -- the
Phase 61-72 deviation, documented in the status file) live
in phase73-work/finals73.py and finals73-fence2.py; the
primitive-step audit is Part 4 of finals73.py.
"""
import sys
sys.path.insert(0, '/home/hatch/workspace/busy-beaver/rocq')
sys.path.insert(0, '/home/hatch/workspace/busy-beaver/phase73-work')
import hsim50
import hsim55
from hsim55 import lemmastep, _matches, norm
from rle_classify import classify_rle

TOP26F = (145941053091, 22294047517, 11347936802, 5868482479,
          3006963066, 245140838, 31687688, 13880557, 8471662,
          1060669, 174239, 104511, 17481, 12514, 2964, 523,
          265, 14, 5)
TOP27F = (314176153701, 157288989893, 5868482479,
          3006963066, 245140838, 31687688, 13880557, 8471662,
          1060669, 174239, 104511, 17481, 12514, 2964, 523,
          265, 14, 5)
S27 = 1270499756129
SH27 = 1808013721807
F27 = (658375001412,) + TOP26F
F28 = (S27,) + TOP27F


def SP(n):
    return ((1, 2),) * n


def W(r27, b):
    return ((r27, 2), (1, 1)) + SP(b - 1)


def TOP26(j, b):
    return ('B', TOP26F, 658375001412, 1, 904006860901, W(2 * j, b), 1)


CASCADE73_WPS = [
    ('C', (22294047517, 11347936802, 5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 145941053090, 658375001410, 2, (('P', 1, 1), ('R', 904006860902), 'W'), 1),  # P PX2A
    ('C', (22294047517, 11347936802, 5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 145941053089, 1, 2, (('P', 658375001408, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # P PUSH
    ('B', (22294047517, 11347936802, 5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 145941053089, 1, 4, (('P', 658375001408, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # P TDN
    ('C', (22294047517, 11347936802, 5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 145941053089, 3, 2, (('P', 658375001406, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # sTUP
    ('C', (22294047517, 11347936802, 5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 0, 3, 2, (('R', 145941053089), ('P', 366492895228, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # DIPGRIND 145941053089 366492895228
    ('C', (5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 11347936801, 22294047515, 2, (('P', 1, 1), ('R', 145941053091), ('P', 366492895228, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # P PX2A
    ('B', (5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 11347936801, 1, 22294047518, (('P', 1, 1), ('R', 145941053091), ('P', 366492895228, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # hGRIND 11147023756
    ('B', (5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 11347936802, 1, 22294047519, (('R', 145941053091), ('P', 366492895228, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # P POP
    ('B', (5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 157288989893, 1, 314176153701, (('P', 366492895228, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # M pop12 (145941053091,)
    ('C', (5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 157288989893, 314176153700, 2, (('P', 366492895226, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # sTUP
    ('B', (5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 157288989892, 1, 314176153700, (('P', 2, 2), ('P', 366492895226, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # hGRIND_even 157088076848
    ('C', (157288989893, 5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 314176153700, 1, 2, (('P', 366492895224, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # P TUP2_1
    ('B', (157288989893, 5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 314176153700, 1, 4, (('P', 366492895224, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # P TDN
    ('C', (157288989893, 5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 314176153700, 3, 2, (('P', 366492895222, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # sTUP
    ('B', (157288989893, 5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 314176153700, 1, 366492895226, (('P', 2, 2), ('P', 1, 1), ('R', 904006860902), 'W'), 1),  # CLEANG_even 183246447610
    ('B', (314176153701, 157288989893, 5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 366492895227, 1, 3, (('R', 904006860902), 'W'), 1),  # P TRANS2_1
    ('B', (314176153701, 157288989893, 5868482479, 3006963066, 245140838, 31687688, 13880557, 8471662, 1060669, 174239, 104511, 17481, 12514, 2964, 523, 265, 14, 5), 1270499756129, 1, 1808013721807, ('W',), 1),  # M pop12 (904006860902,)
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
    w = W(2 * (j - 904006860903), b)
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
    src = TOP26(j, b)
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
    """The front segment TOP26(j, b) -> DIP27 spine (waypoints
    0..5), with check_chain's skip recording + lemmastep
    replay verification and early exit at the spine."""
    rle = waypoints_rle(j, b)
    w = W(2 * (j - 904006860903), b)
    pts = [norm(expand_cfg(c, w)) for c in rle[:6]]
    pos = -1
    anchor = norm(TOP26(j, b))
    skips = []
    for rec in swalk(TOP26(j, b), max_steps=20000000):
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
    """The full asserted waypoint chain TOP26 -> ... -> TOP27
    (plus the r27 = 2 / 4 / 6 and band closing waypoints), in
    run-length form.  Kept unexpanded -- at this phase's scale
    one expanded chain is ~1808 TB of tuples."""
    j27 = j - 904006860903
    tail = (('P', 1, 1), ('R', b - 1))
    pts = []
    pts.append(('C', TOP26F, 658375001412, 904006860900, 2,
                (('P', 2 * j - 2, 2),) + tail, 1))
    pts.append(('B', TOP26F, 658375001411, 1, 904006860900,
                (('P', 2, 2), ('P', 2 * j - 2, 2)) + tail, 1))
    pts.append(('C', F27, 904006860900, 1, 2,
                (('P', 2 * j - 4, 2),) + tail, 1))
    pts.append(('B', F27, 904006860900, 1, 4,
                (('P', 2 * j - 4, 2),) + tail, 1))
    pts.append(('C', F27, 904006860900, 3, 2,
                (('P', 2 * j - 6, 2),) + tail, 1))
    pts.append(('C', F27, 0, 3, 2, (('R', 904006860900), 'W'), 1))
    pts.extend(CASCADE73_WPS)
    if j27 == 1:
        pts.append(('B', (S27 + 1,) + TOP27F, SH27 + 1, 1, 3,
                    (('R', b - 1),), 1))
    elif j27 == 2:
        pts.append(('C', TOP27F, S27, SH27 - 1, 2,
                    (('P', 2, 2), ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('B', TOP27F, S27 - 1, 1, SH27 - 1,
                    (('P', 2, 2), ('P', 2, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('B', (SH27, S27) + TOP27F, 3, 1, 3,
                    (('R', b - 1),), 1))
    elif j27 == 3:
        pts.append(('C', TOP27F, S27, SH27 - 1, 2,
                    (('P', 4, 2), ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('B', TOP27F, S27 - 1, 1, SH27 - 1,
                    (('P', 2, 2), ('P', 4, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('C', F28, SH27 - 1, 1, 2,
                    (('P', 2, 2), ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('B', F28, SH27 - 1, 1, 4,
                    (('P', 2, 2), ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('B', (SH27, S27) + TOP27F, 5, 1, 3,
                    (('R', b - 1),), 1))
    else:
        pts.append(('C', TOP27F, S27, SH27 - 1, 2,
                    (('P', 2 * j27 - 2, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('B', TOP27F, S27 - 1, 1, SH27 - 1,
                    (('P', 2, 2), ('P', 2 * j27 - 2, 2),
                     ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('C', F28, SH27 - 1, 1, 2,
                    (('P', 2 * j27 - 4, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('B', F28, SH27 - 1, 1, 4,
                    (('P', 2 * j27 - 4, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('C', F28, SH27 - 1, 3, 2,
                    (('P', 2 * j27 - 6, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('B', F28, SH27 - 1, 1, 2 * j27 - 2,
                    (('P', 2, 2), ('P', 1, 1), ('R', b - 1)), 1))
    return pts


def TOP27(j27, b):
    return ('B', TOP27F, S27, 1, SH27, W(2 * j27, b), 1)


def main():
    print('hsim73: Parts 1/1b/1c are not executed by this file '
          '(Phase 60-72 pattern).')
    print('Run phase73-work/finals73.py (Parts 2 + 4) and '
          'phase73-work/finals73-fence2.py (Part 3).')


if __name__ == '__main__':
    main()
