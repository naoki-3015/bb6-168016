(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64cq. *)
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
               Grind32e16 Grind32e17 Grind32e18 Grind32e19 Grind32e20 Grind32e21 Grind32e22 Grind32e24 Grind32e25 Grind32e26 Grind32e27 Grind32e45 Grind32e55 Grind32m1 Grind32m3 Grind32m6 Grind32g50.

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

Lemma CASCADE64cq : forall w,
  hsteps (HB [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351354 1 68161605 ((74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 74141867 1 3 (repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 3065: sTUP *)
  apply (hsteps_trans _ (HC [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351354 68161604 2 ((74141866, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X361.
    rewrite NUM64X362.
    apply (sTUP [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351354 68161605 74141868 2 ((1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3066: hGRIND_even 34080800 *)
  apply (hsteps_trans _ (HB [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351353 1 68161604 ((2, 2) :: (74141866, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X363.
    rewrite NUM64X364.
    apply (hGRIND_even 34080800 [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351353 ((74141866, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); [exact P64u3066 | exact P64s3066].
  }
  (* step 3067: P TUP2_1 *)
  apply (hsteps_trans _ (HC [37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 68161604 1 2 ((74141864, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X365.
    rewrite NUM64X366.
    rewrite NUM64X367.
    apply (sTUP2_1 [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351353 68161603 74141866 ((1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3068: P TDN *)
  apply (hsteps_trans _ (HB [37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 68161604 1 4 ((74141864, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 68161604 ((74141864, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 3069: sTUP *)
  apply (hsteps_trans _ (HC [37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 68161604 3 2 ((74141862, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X368.
    apply (sTUP [37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 68161604 4 74141864 2 ((1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3070: CLEANG_even 37070930 *)
  apply (hsteps_trans _ (HB [37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 68161604 1 74141866 ((2, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X369.
    rewrite NUM64X370.
    apply (CLEANG_even 37070930 [37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 68161604 ((1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); exact P64s3070.
  }
  (* step 3071: P TRANS2_1 *)
  rewrite NUM64X371.
  rewrite NUM64X372.
  rewrite NUM64X373.
  apply (sTRANS2_1 [37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 68161604 74141865 1 (repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64cr: steps 3072-3072 of the CASCADE64 chain. *)
