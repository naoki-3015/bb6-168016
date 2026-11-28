(* ================================================================= *)
(* Phase 65 (tail): the r19 = 6 closing (TOP65_6). *)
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
               Grind33a Grind33ab Grind33h.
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

Lemma TOP65_6 : forall beta, 2 <= beta ->
  hsteps (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565561 1 4879104351
            ((6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [4879104351; 3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
            (beta + 4) 1 (2 * beta + 1) [] 1).
Proof.
  intros beta Hb.
  apply (hsteps_trans _ (HC [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
    3482565561 4879104350 2
    ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM65h.
    apply (sTUP [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565561 4879104351
           6 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S65h0 | lia]. }
  apply (hsteps_trans _ (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
    3482565560 1 4879104350 ((2, 2) :: (4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM65a. rewrite NUM65b.
    apply (hGRIND_even 2439552173 [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
           3482565560 ((4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S65g1 | exact S65g2]. }
  apply (hsteps_trans _ (HC [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350 1 2
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM65i'. rewrite NUM65b.
    assert (E : ((4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 3482565560
           4879104349 4 ((1, 1) :: repeat (1, 2) (beta - 1)) 1); lia. }
  apply (hsteps_trans _ (HB [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350 1 4
    ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 4879104350
           ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HB [4879104351; 3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 5 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM65e'.
    apply (sTRANS2_1 [3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5]
           4879104350 3 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  replace (beta + 4) with (5 + (beta - 1)) by lia.
  apply (CASCADE_POPFIN [4879104351; 3482565561; 739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 5 beta); lia.
Qed.

Print Assumptions TOP65_6.
