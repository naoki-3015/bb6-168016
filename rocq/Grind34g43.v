(* ================================================================= *)
(* Phase 66: CASCADE66 segments CASCADE66ca. *)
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
               Grind34e1 Grind34e12 Grind34e23 Grind34m1 Grind34g42.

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

Lemma CASCADE66ca : forall w,
  hsteps (HB [852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 7507436 1 11807027 ((11544772, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)
         (HB [11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11544771 1 3 (repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
Proof.
  intro w.
  (* step 2514: sTUP *)
  apply (hsteps_trans _ (HC [852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 7507436 11807026 2 ((11544770, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X233.
    rewrite NUM66X234.
    apply (sTUP [852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 7507436 11807027 11544772 2 ((1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 2515: hGRIND_even 5903511 *)
  apply (hsteps_trans _ (HB [852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 7507435 1 11807026 ((2, 2) :: (11544770, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X235.
    rewrite NUM66X236.
    apply (hGRIND_even 5903511 [852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 7507435 ((11544770, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); [exact P66u2515 | exact P66s2515].
  }
  (* step 2516: P TUP2_1 *)
  apply (hsteps_trans _ (HC [7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11807026 1 2 ((11544768, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X237.
    rewrite NUM66X238.
    rewrite NUM66X239.
    apply (sTUP2_1 [852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 7507435 11807025 11544770 ((1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 2517: P TDN *)
  apply (hsteps_trans _ (HB [7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11807026 1 4 ((11544768, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    apply (sTDN [7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11807026 ((11544768, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1).
  }
  (* step 2518: sTUP *)
  apply (hsteps_trans _ (HC [7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11807026 3 2 ((11544766, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X240.
    apply (sTUP [7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11807026 4 11544768 2 ((1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
  }
  (* step 2519: CLEANG_even 5772382 *)
  apply (hsteps_trans _ (HB [7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11807026 1 11544770 ((2, 2) :: (1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1)).
  {
    rewrite NUM66X241.
    rewrite NUM66X242.
    apply (CLEANG_even 5772382 [7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11807026 ((1, 1) :: repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); exact P66s2519.
  }
  (* step 2520: P TRANS2_1 *)
  rewrite NUM66X243.
  rewrite NUM66X244.
  rewrite NUM66X245.
  apply (sTRANS2_1 [7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 11807026 11544769 1 (repeat (1, 2) 51480612 ++ (203670311, 2) :: (1, 1) :: repeat (1, 2) 739869489 ++ (2002826581, 2) :: (1, 1) :: repeat (1, 2) 4879104352 ++ w) 1); closearith.
Qed.

(* CASCADE66cb: steps 2521-2521 of the CASCADE66 chain. *)
