#!/usr/bin/env python3
"""Machine-side harness for Phase 65 of the #168016 Rocq
mechanisation: the NINETEENTH descent (TAIL2_END19 at TOP18,
j >= 2439552176).  Same machinery as hsim64.py (itself from
hsim50-63): expand/check_chain/front_check operate on
RLE-encoded stacks.

Setting: the front takes TOP18(j, b) -- HB TOP18F 1714721272 1
2439552173 W -- through TUP, hGRIND_even 1219776084, TUP2_1,
TDN, TUP to GRIND19 (HC F19 2439552172 3 2 W), F19 = (1714721272,)
+ TOP18F, and DIPGRIND (2439552172, 2*j19) descends to the
CASCADE65 initial config HC F19 0 3 2 (SP(2439552172) ++ W),
W = ((2*j19, 2), (1, 1)) + SP(b - 1), j19 = j - 2439552175.
CASCADE65 (17 steps, uniform in beta modulo the tail) lands
at TOP19 -- HB TOP19F 3482565561 1 4879104351 W.  The TOP19
frame SHRANK by one block against TOP18 (12 blocks against
13).  Closings at TOP19, by r19 = 2*j19:
  * r19 = 2: TRANS2_1 + CASCADE_POPFIN onto HB
    [(3482565562); TOP19F] (4879104351 + b - 1) 1 3 [].
  * r19 = 4: TUP + hGRIND_even 2439552173 + TRANS2_2 +
    CASCADE_POPFIN onto HB [4879104351; 3482565561; TOP19F]
    (b + 2) 1 (2b + 1) [].
  * r19 = 6: TUP + hGRIND_even 2439552173 + TUP2_1 + TDN +
    TRANS2_1 + CASCADE_POPFIN onto the same frame with
    A = b + 4.
  * 8 <= r19 <= 9758208706 (band 19): TUP + hGRIND_even
    2439552173 + TUP2_1 + TDN + TUP + CLEANG_even at counter
    4879104350, then TRANS2_1 + CASCADE_POPFIN onto the same
    frame with A = r19 + b - 2.
  * r19 >= 9758208708 (the twentieth fence): GRIND20 --
    HC F20 4879104350 3 2 ((r19 - 6, 2) :: W), F20 =
    (3482565561,) + TOP19F -- and DIPGRIND (4879104350,
    r19 - 9758208706) descends a twentieth time: the
    residual TAIL2_END20 (Grind33p.v).

Parts 1/1b/1c are NOT executed by this file (Phase 60-64
pattern): Part 2 (TOP19 finals) and Part 3 (the twentieth
fence, at classify granularity -- the Phase 61-64 deviation,
documented in the status file) live in
phase65-work/finals65.py and finals65-fence2.py; the
primitive-step audit is Part 4 of finals65.py.
"""
import sys
sys.path.insert(0, '/home/hatch/workspace/busy-beaver/rocq')
sys.path.insert(0, '/home/hatch/workspace/busy-beaver/phase65-work')
import hsim50
import hsim55
from hsim55 import lemmastep, _matches, norm
from rle_classify import classify_rle

TOP18F = (335853941, 68161605, 37351354, 9823275, 5805225,
          994087, 525874, 62734, 13141, 6734, 532, 64, 5)
TOP19F = (739869489, 373205295, 9823275, 5805225, 994087,
          525874, 62734, 13141, 6734, 532, 64, 5)
S19 = 3482565561
SH19 = 4879104351
F19 = (1714721272,) + TOP18F
F20 = (S19,) + TOP19F


def SP(n):
    return ((1, 2),) * n


def W(r19, b):
    return ((r19, 2), (1, 1)) + SP(b - 1)


def TOP18(j, b):
    return ('B', TOP18F, 1714721272, 1, 2439552173, W(2 * j, b), 1)


CASCADE65_WPS = [
    ('C', (68161605, 37351354, 9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 335853940, 1714721270, 2, (('P', 1, 1), ('R', 2439552174), 'W'), 1),  # P PX2A
    ('C', (68161605, 37351354, 9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 335853939, 1, 2, (('P', 1714721268, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # P PUSH
    ('B', (68161605, 37351354, 9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 335853939, 1, 4, (('P', 1714721268, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # P TDN
    ('C', (68161605, 37351354, 9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 335853939, 3, 2, (('P', 1714721266, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # sTUP
    ('C', (68161605, 37351354, 9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 0, 3, 2, (('R', 335853939), ('P', 1043013388, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # DIPGRIND 335853939 1043013388
    ('C', (9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 37351353, 68161603, 2, (('P', 1, 1), ('R', 335853941), ('P', 1043013388, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # P PX2A
    ('B', (9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 37351353, 1, 68161606, (('P', 1, 1), ('R', 335853941), ('P', 1043013388, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # hGRIND 34080800
    ('B', (9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 37351354, 1, 68161607, (('R', 335853941), ('P', 1043013388, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # P POP
    ('B', (9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 373205295, 1, 739869489, (('P', 1043013388, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # M pop12 (335853941,)
    ('C', (9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 373205295, 739869488, 2, (('P', 1043013386, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # sTUP
    ('B', (9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 373205294, 1, 739869488, (('P', 2, 2), ('P', 1043013386, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # hGRIND_even 369934742
    ('C', (373205295, 9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 739869488, 1, 2, (('P', 1043013384, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # P TUP2_1
    ('B', (373205295, 9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 739869488, 1, 4, (('P', 1043013384, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # P TDN
    ('C', (373205295, 9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 739869488, 3, 2, (('P', 1043013382, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # sTUP
    ('B', (373205295, 9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 739869488, 1, 1043013386, (('P', 2, 2), ('P', 1, 1), ('R', 2439552174), 'W'), 1),  # CLEANG_even 521506690
    ('B', (739869489, 373205295, 9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 1043013387, 1, 3, (('R', 2439552174), 'W'), 1),  # P TRANS2_1
    ('B', (739869489, 373205295, 9823275, 5805225, 994087, 525874, 62734, 13141, 6734, 532, 64, 5), 3482565561, 1, 4879104351, ('W',), 1),  # M pop12 (2439552174,)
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
    w = W(2 * (j - 2439552175), b)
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
    src = TOP18(j, b)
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
    """The front segment TOP18(j, b) -> DIP19 spine (waypoints
    0..5), with check_chain's skip recording + lemmastep
    replay verification and early exit at the spine."""
    rle = waypoints_rle(j, b)
    w = W(2 * (j - 2439552175), b)
    pts = [norm(expand_cfg(c, w)) for c in rle[:6]]
    pos = -1
    anchor = norm(TOP18(j, b))
    skips = []
    for rec in swalk(TOP18(j, b), max_steps=20000000):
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
    """The full asserted waypoint chain TOP18 -> ... -> TOP19
    (plus the r19 = 2 / 4 / 6 and band closing waypoints), in
    run-length form.  Kept unexpanded -- at this phase's scale
    one expanded chain is ~3 TB of tuples."""
    j19 = j - 2439552175
    tail = (('P', 1, 1), ('R', b - 1))
    pts = []
    pts.append(('C', TOP18F, 1714721272, 2439552172, 2,
                (('P', 2 * j - 2, 2),) + tail, 1))
    pts.append(('B', TOP18F, 1714721271, 1, 2439552172,
                (('P', 2, 2), ('P', 2 * j - 2, 2)) + tail, 1))
    pts.append(('C', F19, 2439552172, 1, 2,
                (('P', 2 * j - 4, 2),) + tail, 1))
    pts.append(('B', F19, 2439552172, 1, 4,
                (('P', 2 * j - 4, 2),) + tail, 1))
    pts.append(('C', F19, 2439552172, 3, 2,
                (('P', 2 * j - 6, 2),) + tail, 1))
    pts.append(('C', F19, 0, 3, 2, (('R', 2439552172), 'W'), 1))
    pts.extend(CASCADE65_WPS)
    if j19 == 1:
        pts.append(('B', (S19 + 1,) + TOP19F, SH19 + 1, 1, 3,
                    (('R', b - 1),), 1))
    elif j19 == 2:
        pts.append(('C', TOP19F, S19, SH19 - 1, 2,
                    (('P', 2, 2), ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('B', TOP19F, S19 - 1, 1, SH19 - 1,
                    (('P', 2, 2), ('P', 2, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('B', (SH19, S19) + TOP19F, 3, 1, 3,
                    (('R', b - 1),), 1))
    elif j19 == 3:
        pts.append(('C', TOP19F, S19, SH19 - 1, 2,
                    (('P', 4, 2), ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('B', TOP19F, S19 - 1, 1, SH19 - 1,
                    (('P', 2, 2), ('P', 4, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('C', F20, SH19 - 1, 1, 2,
                    (('P', 2, 2), ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('B', F20, SH19 - 1, 1, 4,
                    (('P', 2, 2), ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('B', (SH19, S19) + TOP19F, 5, 1, 3,
                    (('R', b - 1),), 1))
    else:
        pts.append(('C', TOP19F, S19, SH19 - 1, 2,
                    (('P', 2 * j19 - 2, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('B', TOP19F, S19 - 1, 1, SH19 - 1,
                    (('P', 2, 2), ('P', 2 * j19 - 2, 2),
                     ('P', 1, 1), ('R', b - 1)), 1))
        pts.append(('C', F20, SH19 - 1, 1, 2,
                    (('P', 2 * j19 - 4, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('B', F20, SH19 - 1, 1, 4,
                    (('P', 2 * j19 - 4, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('C', F20, SH19 - 1, 3, 2,
                    (('P', 2 * j19 - 6, 2), ('P', 1, 1),
                     ('R', b - 1)), 1))
        pts.append(('B', F20, SH19 - 1, 1, 2 * j19 - 2,
                    (('P', 2, 2), ('P', 1, 1), ('R', b - 1)), 1))
    return pts


def TOP19(j19, b):
    return ('B', TOP19F, S19, 1, SH19, W(2 * j19, b), 1)


def main():
    print('hsim65: Parts 1/1b/1c are not executed by this file '
          '(Phase 60-64 pattern).')
    print('Run phase65-work/finals65.py (Parts 2 + 4) and '
          'phase65-work/finals65-fence2.py (Part 3).')


if __name__ == '__main__':
    main()
