(* ================================================================= *)
(* Phase 65: CASCADE65 segments CASCADE65c. *)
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
               Grind33e15 Grind33e16 Grind33e17 Grind33e18 Grind33e19 Grind33e2 Grind33e20 Grind33e3 Grind33e4 Grind33e5 Grind33e6 Grind33e7 Grind33e8 Grind33m1 Grind33m2 Grind33m3 Grind33g1.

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

Lemma CASCADE65c : forall w,
  hsteps (HB [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 373205295 1 739869489 ((1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)
         (HB [739869489; 373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 1043013387 1 3 (repeat (1, 2) 2439552174 ++ w) 1).
Proof.
  intro w.
  (* step 10: sTUP *)
  apply (hsteps_trans _ (HC [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 373205295 739869488 2 ((1043013386, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    rewrite NUM65X9.
    rewrite NUM65X10.
    apply (sTUP [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 373205295 739869489 1043013388 2 ((1, 1) :: repeat (1, 2) 2439552174 ++ w) 1); closearith.
  }
  (* step 11: hGRIND_even 369934742 *)
  apply (hsteps_trans _ (HB [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 373205294 1 739869488 ((2, 2) :: (1043013386, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    rewrite NUM65X11.
    rewrite NUM65X12.
    apply (hGRIND_even 369934742 [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 373205294 ((1043013386, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1); [exact P65u11 | exact P65s11].
  }
  (* step 12: P TUP2_1 *)
  apply (hsteps_trans _ (HC [373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 739869488 1 2 ((1043013384, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    rewrite NUM65X13.
    rewrite NUM65X14.
    rewrite NUM65X15.
    apply (sTUP2_1 [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 373205294 739869487 1043013386 ((1, 1) :: repeat (1, 2) 2439552174 ++ w) 1); closearith.
  }
  (* step 13: P TDN *)
  apply (hsteps_trans _ (HB [373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 739869488 1 4 ((1043013384, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    apply (sTDN [373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 739869488 ((1043013384, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1).
  }
  (* step 14: sTUP *)
  apply (hsteps_trans _ (HC [373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 739869488 3 2 ((1043013382, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    rewrite NUM65X16.
    apply (sTUP [373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 739869488 4 1043013384 2 ((1, 1) :: repeat (1, 2) 2439552174 ++ w) 1); closearith.
  }
  (* step 15: CLEANG_even 521506690 *)
  apply (hsteps_trans _ (HB [373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 739869488 1 1043013386 ((2, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)).
  {
    rewrite NUM65X17.
    rewrite NUM65X18.
    apply (CLEANG_even 521506690 [373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 739869488 ((1, 1) :: repeat (1, 2) 2439552174 ++ w) 1); exact P65s15.
  }
  (* step 16: P TRANS2_1 *)
  rewrite NUM65X19.
  rewrite NUM65X20.
  rewrite NUM65X21.
  apply (sTRANS2_1 [373205295; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 739869488 1043013385 1 (repeat (1, 2) 2439552174 ++ w) 1); closearith.
Qed.

(* CASCADE65d: steps 17-17 of the CASCADE65 chain. *)
