(* ================================================================= *)
(* Phase 66: CASCADE66 segments CASCADE66cg. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind34e3 Grind34e38 Grind34e39 Grind34e4 Grind34e40 Grind34e41 Grind34e42 Grind34e5 Grind34e6 Grind34e7 Grind34m1 Grind34m2 Grind34m3 Grind34g48.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE66cg : forall w,
  hsteps (HB [63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 842830717 1 1683409291 ((2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)
         (HB [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 1683409290 1 2002826580 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
Proof.
  intro w.
  (* step 2531: sTUP *)
  apply (hsteps_trans _ (HC [63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 842830717 1683409290 2 ((2002826579, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X258.
    rewrite NUM66X259.
    apply (sTUP [63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 842830717 1683409291 2002826581 2 ((1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 2532: hGRIND_even 841704643 *)
  apply (hsteps_trans _ (HB [63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 842830716 1 1683409290 ((2, 2) :: (2002826579, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X260.
    rewrite NUM66X261.
    apply (hGRIND_even 841704643 [63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 842830716 ((2002826579, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); [exact P66u2532 | exact P66s2532].
  }
  (* step 2533: P TUP2_1 *)
  apply (hsteps_trans _ (HC [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 1683409290 1 2 ((2002826577, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X262.
    rewrite NUM66X263.
    rewrite NUM66X264.
    apply (sTUP2_1 [63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 842830716 1683409289 2002826579 ((1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 2534: P TDN *)
  apply (hsteps_trans _ (HB [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 1683409290 1 4 ((2002826577, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    apply (sTDN [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 1683409290 ((2002826577, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
  }
  (* step 2535: sTUP *)
  apply (hsteps_trans _ (HC [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 1683409290 3 2 ((2002826575, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X265.
    apply (sTUP [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 1683409290 4 2002826577 2 ((1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 2536: CLEANG_odd 1001413286 *)
  rewrite NUM66X266.
  rewrite NUM66X267.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 4879104352 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) by sec_eq.
  apply (CLEANG_odd 1001413286 [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 1683409290 ((1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); exact P66s2536.
Qed.

(* CASCADE66ch: steps 2537-2537 of the CASCADE66 chain. *)
