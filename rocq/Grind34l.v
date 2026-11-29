(* ================================================================= *)
(* Phase 66 (tail): the TOP20 front (TOP66_TO_TOP20). *)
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
               Grind33a Grind33ab Grind33h
               Grind34a Grind34h Grind34j.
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

(* ----------------------------------------------------------------- *)
(* TOP66_TO_TOP20: the TOP19 state at (2j, 2) reaches TOP19 at     *)
(* the pair (2 * (j - 4879104353), 2).  The front is the Phase 65   *)
(* front verbatim at the new constants: the first TUP rewrites     *)
(* via NUM65h (4879104350 = 4879104351 - 1, inherited from           *)
(* Grind33a.v), the hGRIND_even 2439552173 step rewrites the goal   *)
(* by NUM65a / NUM65b, and the TUP2_1 step rewrites via NUM65i' /  *)
(* NUM65b.  The two closed <= premises of the front steps are      *)
(* discharged by the leb lemmas S65h0 / S65g1 / S65g2 / S66a1,     *)
(* never by lia on the 4879M atoms.                                 *)
(* ----------------------------------------------------------------- *)

Lemma TOP66_TO_TOP20 : forall j beta, 4879104354 <= j -> 2 <= beta ->
  hsteps (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565561 1 4879104351
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [842830717; 63025383; 11807027; 7507436; 852443; 349099; 218947; 24705; 16550; 2582; 921; 608; 83; 33; 19; 0] 6562513644 1 11761035287
            ((2 * (j - 4879104353), 2) :: (1, 1)
             :: repeat (1, 2) (beta - 1)) 1).
Proof.
  intros j beta Hj Hb.
  assert (Hj4 : 4 <= j).
  { apply Nat.le_trans with 4879104354; [closearith | exact Hj]. }
  assert (Hr : 1 <= j - 4879104353).
  { assert (E : 4879104353 = 4879104354 - 1)
      by (exact S66f1).
    rewrite E. lia. }
  assert (Heq : 2 * j - 6 = 2 * 4879104350 + 2 * (j - 4879104353)).
  { assert (E1 : 4879104353 = S (S (S 4879104350)))
      by (exact S66f2).
    assert (E2 : 4879104354 = S (S (S (S 4879104350))))
      by (exact S66f3).
    rewrite E1. rewrite E2 in Hj. lia. }
  apply (hsteps_trans _ (HC [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565561
    4879104350 2 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM65h.
    apply (sTUP [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565561 4879104351 (2 * j) 2
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S65h0 | lia]. }
  apply (hsteps_trans _ (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
    3482565560 1 4879104350 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM65a. rewrite NUM65b.
    apply (hGRIND_even 2439552173 [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
           3482565560 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1); [exact S65g1 | exact S65g2]. }
  apply (hsteps_trans _ (HC [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM65i'. rewrite NUM65b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565560
           4879104349 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HC [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
    0 3 2 (repeat (1, 2) 4879104350
     ++ ((2 * (j - 4879104353), 2) :: (1, 1)
         :: repeat (1, 2) (beta - 1))) 1)).
  { rewrite Heq.
    apply (DIPGRIND 4879104350 (2 * (j - 4879104353))
           [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S66a1 | lia]. }
  apply (CASCADE66 ((2 * (j - 4879104353), 2) :: (1, 1)
                    :: repeat (1, 2) (beta - 1))).
Qed.

Print Assumptions TOP66_TO_TOP20.
